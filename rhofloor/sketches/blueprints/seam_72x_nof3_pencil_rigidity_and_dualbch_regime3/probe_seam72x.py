"""Seam 72X exact rational checks."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def check(n, o, e):
  if o != e: raise ValueError((n, o, e))


def rk_mod(rows, p):
  bas = {}
  for rw in rows:
    v = [x % p for x in rw]
    for j in range(len(v)):
      u = v[j]
      if u:
        if j not in bas:
          iv = pow(u, -1, p)
          bas[j] = [(x * iv) % p for x in v]
          break
        v = [(x - u * y) % p for x, y in zip(v, bas[j], strict=True)]
  return len(bas)


def det_q(mat):
  n, sg, a = len(mat), 1, [[Q(x) for x in r] for r in mat]
  for c in range(n):
    pv = next((r for r in range(c, n) if a[r][c]), None)
    if pv is None: return Q(0)
    if pv != c: a[c], a[pv], sg = a[pv], a[c], -sg
    for r in range(c + 1, n):
      if a[r][c]:
        f = a[r][c] / a[c][c]
        a[r][c:] = [a[r][j] - f * a[c][j] for j in range(c, n)]
  out = Q(sg)
  for i in range(n): out *= a[i][i]
  return out


def gmul(a, b, d, pl):
  r, tp = 0, 1 << d
  for _ in range(d):
    if b & 1: r ^= a
    a <<= 1
    if a & tp: a ^= pl
    b >>= 1
  return r


def gtr(u, d, pl):
  c, ac = u, 0
  for _ in range(d): ac ^= c; c = gmul(c, c, d, pl)
  return ac


def par3(m): return 2 if (m.bit_count() & 1) else 1


def chu_vand(a, d):
  lm = [[comb(j, s) for s in range(d + 1)] for j in range(d + 1)]
  um = [[0] * s + [comb(a, k) for k in range(d + 1 - s)] for s in range(d + 1)]
  vm = [[comb(a + j, r) for r in range(d + 1)] for j in range(d + 1)]
  check("lu", [[sum(lm[j][s] * um[s][r] for s in range(d + 1)) for r in range(d + 1)] for j in range(d + 1)], vm)
  check("dt", (det_q(lm), det_q(um), det_q(vm)), (Q(1), Q(1), Q(1)))
  rh, yv, cv = [-1 if ((a + j) & 1) else 1 for j in range(d + 1)], [0] * (d + 1), [0] * (d + 1)
  for j in range(d + 1): yv[j] = rh[j] - sum(lm[j][s] * yv[s] for s in range(j))
  for s in range(d, -1, -1): cv[s] = yv[s] - sum(um[s][r] * cv[r] for r in range(s + 1, d + 1))
  for j in range(d + 1): check("cf", sum(cv[r] * comb(a + j, r) for r in range(d + 1)), rh[j])
  return tuple(cv)


def cv_nof():
  bc = [[tuple(gtr(gmul(1 << i, gmul(y, z, 4, 19), 4, 19), 4, 19) for i in range(4)) for z in range(16)] for y in range(16)]
  ex = []
  for x in range(16):
    rw = []
    for y, z in product(range(16), repeat=2):
      tv = gtr(gmul(x, gmul(y, z, 4, 19), 4, 19), 4, 19)
      check("t4", sum(((x >> i) & 1) * bc[y][z][i] for i in range(4)) & 1, tv); rw.append(1 + tv)
    ex.append(rw)
  dst = []
  for d in (2, 3):
    sb = [s for r in range(d + 1) for s in combinations(range(4), r)]
    ct = {a: chu_vand(a, d) for a in (0, 1)}
    al = [[[1 if all((x >> i) & 1 for i in s) else 0] * 16 for x in range(16)] for s in sb]
    check("r1", tuple(rk_mod(a, 3) for a in al), (1,) * len(sb))
    ap, te, mf = [[0] * 256 for _ in range(16)], 0, Q(0)
    for y, z in product(range(16), repeat=2):
      bv, cl = bc[y][z], y * 16 + z
      cv = ct[1 if (d == 2 and sum(bv) == 4) else 0]
      for si, s in enumerate(sb):
        if all(bv[i] for i in s):
          gv = cv[len(s)] % 3
          for x in range(16): ap[x][cl] = (ap[x][cl] + al[si][x][0] * gv) % 3
      fe = sum(ap[x][cl] != ex[x][cl] for x in range(16)); te += fe; mf = max(mf, Q(fe, 16))
    dst.append((len(sb), rk_mod(ap, 3), Q(te, 4096), mf))
  c1 = chu_vand(0, 1)
  h3 = [[par3(x & u) for u in range(8)] for x in range(8)]
  hp = [[(c1[0] + c1[1] * ((x & u).bit_count())) % 3 for u in range(8)] for x in range(8)]
  rh, d2 = rk_mod(hp, 3), Q(sum(h3[x][u] != hp[x][u] for x, u in product(range(8), repeat=2)), 64)
  um = [[sum(gtr(gmul(1 << i, gmul(y, z, 3, 11), 3, 11), 3, 11) << i for i in range(3)) for z in range(8)] for y in range(8)]
  se, ms = Q(0), Q(1)
  for a, b in product(range(8), repeat=2):
    sb, mt, er = par3(a & b), [], 0
    for x in range(8):
      sx, rw = par3(x & b), []
      for y, z in product(range(8), repeat=2):
        u = um[y][z]
        vl = (sb * sx * par3(a & u) * hp[x ^ a][u ^ b]) % 3
        rw.append(vl); er += vl != h3[x][u]
      mt.append(rw)
    check("sr", rk_mod(mt, 3), rh); eq = Q(er, 512); se += eq; ms = min(ms, eq)
  check("sv", se * Q(1, 64), d2)
  return rk_mod(ex, 3), tuple(dst), rh, d2, ms


def shift_rm2():
  pts, s2 = list(product(range(4), repeat=3)), {1: (0, 1), 2: (0, 2), 3: (0, 1, 2, 3)}
  anf = lambda fn: sum((sum(fn(x, y, z) for x in s2[mx] for y in s2[my] for z in s2[mz]) & 1) for mx, my, mz in product((1, 2, 3), repeat=3))
  tok = 0
  for ix, iy, iz in product((0, 1), repeat=3):
    fn = lambda x, y, z, a=ix, b=iy, c=iz: ((x >> a) & (y >> b) & (z >> c)) & 1
    check("w8", sum(fn(x, y, z) for x, y, z in pts), 8)
    for sa, sb, sc in pts: check("ts", anf(lambda x, y, z: fn(x ^ sa, y ^ sb, z ^ sc) ^ fn(x, y, z)), 0)
    tok += 1
  f1 = lambda x, y, z: (x & (x >> 1) & y & z) & 1
  f2 = lambda x, y, z: (x & (x >> 1) & y & (y >> 1) & z & (z >> 1)) & 1
  check("f0", (f1(1, 1, 1), f2(1, 3, 3), f2(3, 1, 3), f2(3, 3, 1)), (0, 0, 0, 0))
  b1 = sum(1 for sa, sb, sc in pts if anf(lambda x, y, z: f1(x ^ sa, y ^ sb, z ^ sc) ^ f1(x, y, z)))
  b2 = sum(1 for sa, sb, sc in pts if anf(lambda x, y, z: f2(x ^ sa, y ^ sb, z ^ sc) ^ f2(x, y, z)))
  df = lambda a, b, c: 1 + (f2(2 ^ a, 3 * b, 3 * c) ^ f2(a, 3 * b, 3 * c))
  rkd = rk_mod([[df(0, 0, 0), df(0, 0, 1), 0, 0], [df(0, 1, 0), df(0, 1, 1), 0, 0], [0, 0, df(1, 0, 0), df(1, 0, 1)], [0, 0, df(1, 1, 0), df(1, 1, 1)]], 3)
  wh = {tuple(par3(x & u) for x in range(8)) for u in range(8)}
  tc = {tuple(1 + gtr(gmul(x, gmul(y, z, 3, 11), 3, 11), 3, 11) for x in range(8)) for y, z in product(range(8), repeat=2)}
  check("tw", tc, wh)
  qp = lambda v: (v & (v >> 1) & 1, v & (v >> 2) & 1, (v >> 1) & (v >> 2) & 1)
  fr = lambda x, y, z: (sum(a & b & c for a, b, c in zip(qp(x), qp(y), qp(z), strict=True)) ^ (x & (y >> 1) & (z >> 2)) ^ ((x >> 1) & (y >> 2) & z) ^ ((x >> 2) & y & (z >> 1))) & 1
  rc = {tuple(1 + fr(x, y, z) for x in range(8)) for y, z in product(range(8), repeat=2)}
  vr = rk_mod([[x & 1, (x >> 1) & 1, (x >> 2) & 1, *qp(x)] for x in range(8)], 2)
  return tok, b1, b2, rkd, len(tc), len(rc), len(rc - wh), vr, (1 << 8) - (3 ** 5)


def peirce_rk7():
  pq = lambda a, b, c, d: [[a, b, 0, 0], [c, -d, 0, 0], [0, 0, a, -b], [0, 0, -c, -d]]
  qs = 0
  for a, b, c, d in product((-1, 0, 1), repeat=4):
    dv = det_q(pq(a, b, c, d)); check("dq", dv, Q((a * d + b * c) ** 2)); qs += int(dv)

  def sd(fm):
    h = [0] * 5
    for a, b, c, d in product((0, 1, 2), repeat=4): h[rk_mod(fm(a, b, c, d), 3)] += 1
    return tuple(h)

  dm = sd(lambda a, b, c, d: [[a, b, 0, 0], [c, d, 0, 0], [0, 0, a, b], [0, 0, c, d]])
  dg = sd(lambda a, b, c, d: [[a, b, 0, 0], [c, d, 0, 0], [0, 0, a, b], [0, 0, c, -d]])
  check("mq", dm, sd(pq))
  vs = [v for v in product((0, 1, 2), repeat=4) if any(v) and next(c for c in v if c) == 1]
  ot = tuple(i * 4 + j for i in range(4) for j in range(4) if (i,j) not in {(0,0),(1,2),(0,1),(1,3),(2,0),(3,2),(2,1),(3,3)})

  def qps(sg):
    bq = {}
    for u, v in product(vs, repeat=2):
      m = tuple((u[i] * v[j]) % 3 for i in range(4) for j in range(4))
      q = ((m[6] - m[0]) % 3, (m[7] - m[1]) % 3, (m[14] - m[8]) % 3, (m[15] - sg * m[9]) % 3) + tuple(m[k] for k in ot)
      f = next((x for x in q if x), 0)
      qk = tuple((x * f) % 3 for x in q) if f else q
      bq[qk] = bq.get(qk, 0) + 1
    return sum(1 for v in bq.values() if v == 2)

  pm = lambda u, v: (u[0] * v[0] + u[1] * v[2], u[0] * v[1] + u[1] * v[3], u[2] * v[0] + u[3] * v[2], -u[2] * v[1] + u[3] * v[3])
  eb, b4 = (1,0,0,1), ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
  check("ui", (tuple(pm(eb, b) for b in b4), tuple(pm(b, eb) for b in b4)), (b4, b4))
  ad = tuple(a - b for a, b in zip(pm(pm(b4[1], b4[2]), b4[1]), pm(b4[1], pm(b4[2], b4[1])), strict=True))
  pi, kz = {c: i for i, c in enumerate(combinations(range(4), 2))}, []
  for fn in (lambda x, y, z: 1, lambda x, y, z: 1 + ((x & y) ^ (x & z) ^ (y & z)), lambda x, y, z: 1 + (x & y & z)):
    mt = [[0] * 24 for _ in range(16)]
    for x, y, z in product((0, 1), repeat=3):
      u, v, w, val = 2 * x + y, 2 * x + z, 2 * y + z, fn(x, y, z)
      for s in range(u): mt[s * 4 + v][pi[(s, u)] * 4 + w] = (mt[s * 4 + v][pi[(s, u)] * 4 + w] + 2 * val) % 3
      for s in range(u + 1, 4): mt[s * 4 + v][pi[(u, s)] * 4 + w] = (mt[s * 4 + v][pi[(u, s)] * 4 + w] + val) % 3
    kz.append(rk_mod(mt, 3))
  pu = (0, 2, 1, 3)
  f7 = (((1,-1,1,0),(1,1,1,0),(-1,1,1,0)), ((0,1,0,0),(1,1,1,1),(0,1,0,0)), ((1,-1,0,0),(1,1,0,0),(1,0,-1,0)),
        ((0,0,0,1),(0,0,0,1),(0,0,0,-1)), ((0,0,1,0),(0,1,0,0),(1,-1,-1,1)), ((1,0,1,0),(1,0,1,0),(1,-1,0,0)), ((1,-1,1,-1),(0,0,1,0),(0,0,-1,0)))
  gb = lambda a, b, c: 1 - 2 * (a & b & c)
  check("g1", gb(1, 1, 1), -1)
  zh, tf = 0, []
  for u, v, w in product(range(4), repeat=3):
    ev = gb(u >> 1, u & 1, v & 1) if ((u >> 1) == (v >> 1) and (u & 1) == (w >> 1) and (v & 1) == (w & 1)) else 0
    check("r7", sum(a[pu[u]] * b[v] * c[w] for a, b, c in f7), ev); tf.append(ev); zh += 1
  rr = [[a[pu[u]] * b[v] * c[w] for u, v, w in product(range(4), repeat=3)] for a, b, c in f7]
  n6 = sum(rk_mod([*s6, tf], 3) - rk_mod(s6, 3) for s6 in combinations(rr, 6))
  eh = sum(gb(i >> 1, 0, j >> 1) * gb(i & 1, k >> 1, 0) * gb(0, j & 1, k & 1) for i, j, k in product(range(4), repeat=3))
  return qs, dm, dg, qps(1), qps(-1), len(b4), ad, tuple(kz), zh, n6, eh


def dualbch_r3():
  def p16(e):
    r = 1
    for _ in range(e): r = gmul(r, 2, 4, 19)
    return r

  hr = [[(p16((ex * j) % 15) >> b) & 1 for j in range(15)] for ex in (1, 3) for b in range(4)]
  s0, hms = rk_mod(hr, 2), [sum(r[j] << j for j in range(15)) for r in hr]
  ic = [x for x in range(1 << 15) if all(((x & hm).bit_count() & 1) == 0 for hm in hms)]
  ip = [0]
  for hm in hms: ip.extend(u ^ hm for u in ip[:])
  d0, dp = min(x.bit_count() for x in ic if x), min(u.bit_count() for u in ip if u)
  us = min(u for u in ip if u.bit_count() == dp)
  sp = tuple(j for j in range(15) if (us >> j) & 1)
  for r in (1, 2, 3):
    for js in combinations(sp, r):
      mj = sum(1 << j for j in js); check("zl", sum(1 for u in ip if u and (u & ~mj) == 0), 0)
  ci = [0] * 5
  for x in ic: ci[sum((x >> j) & 1 for j in sp)] += 1
  mi, mu = [Q(c, len(ic)) for c in ci], [Q(comb(4, n), 16) for n in range(5)]
  t2, t3, z4 = (lambda z: 2 * z * z - 1), (lambda z: 4 * z * z * z - 3 * z), (lambda n: Q(5 - 2 * n, 3))
  p2, p3 = (lambda n: 1 - t2(z4(n)) / t2(z4(0))), (lambda n: 1 - t3(z4(n)) / t3(z4(0)))
  check("pz", (p2(0), p3(0)), (Q(0), Q(0)))
  e2, e3 = sum((p2(n) * mi[n] for n in range(5)), Q(0)), sum((p3(n) * mi[n] for n in range(5)), Q(0))
  check("dc", (e2, e3), (sum((p2(n) * mu[n] for n in range(5)), Q(0)), sum((p3(n) * mu[n] for n in range(5)), Q(0))))

  def rm(nd):
    ws = []
    for j in range(1, len(nd)):
      dn = nd[j]
      for i in range(1, len(nd)):
        if i != j: dn *= (nd[j] - nd[i])
      ws.append(Q(1, dn))
    return abs(sum(ws, Q(0))) / sum((abs(w) for w in ws), Q(0))

  return (s0, len(ic), d0, dp, sum(mi[1:], Q(0)), sum(mu[1:], Q(0)), sum((Q(n) * mi[n] for n in range(5)), Q(0)),
          e2, max(abs(1 - p2(n)) for n in range(1, 5)), max(abs(1 - (n - comb(n, 2))) for n in range(1, 5)),
          e3, max(abs(1 - p3(n)) for n in range(1, 5)), mi[4] - mu[4], rm((0,1,2,4)), rm((0,1,2,3,4)), rm((0,1,4,9)), abs(1 - p2(8)))


def alt_qchan():
  s4, prs = list(permutations(range(4))), list(combinations(range(4), 2))
  cp, px = (lambda a, b: tuple(b[a[i]] for i in range(4))), {e: i for i, e in enumerate(prs)}
  act = lambda p, mk: sum(1 << px[(min(p[a], p[b]), max(p[a], p[b]))] for i, (a, b) in enumerate(prs) if (mk >> i) & 1)
  check("nc", cp((1, 0, 2, 3), (0, 2, 1, 3)) != cp((0, 2, 1, 3), (1, 0, 2, 3)), True)
  sn, obs = set(), []
  for m in range(1, 64):
    if m not in sn: ob = tuple(sorted({act(p, m) for p in s4})); sn.update(ob); obs.append(ob)
  vw = frozenset(range(8))
  nv = sum(1 for p in s4 if frozenset(act(p, m) for m in vw) != vw)

  def rho(ob, p, sm):
    ix, mt = {m: i for i, m in enumerate(ob)}, [[Q(0)] * len(ob) for _ in range(len(ob))]
    for cl, ch in enumerate(ob):
      ps = act(p, ch); mt[ix[ps]][cl] = Q(-1) if ((ps & sm).bit_count() & 1) else Q(1)
    return mt

  mm = lambda a, b: [[sum((a[i][k] * b[k][j] for k in range(len(a))), Q(0)) for j in range(len(a))] for i in range(len(a))]
  mv = lambda a, v: [sum((a[i][j] * v[j] for j in range(6)), Q(0)) for i in range(6)]
  tp = lambda a: [[a[j][i] for j in range(len(a))] for i in range(len(a))]
  o1, hk = obs[0], 0
  for p1, s1 in ((s4[1],5),(s4[7],19),(s4[13],42)):
    for p2, s2 in ((s4[3],11),(s4[9],27),(s4[20],51)):
      check("hm", mm(rho(o1, p1, s1), rho(o1, p2, s2)), rho(o1, cp(p2, p1), s1 ^ act(p1, s2))); hk += 1
  ao = [(ob, sb) for ob in obs if (sb := tuple(i for i, m in enumerate(ob) if m in vw))]
  for ob, sb in ao:
    mt = rho(ob, s4[5], 3)
    check("mr", sum((mt[r][c] for r in sb for c in range(len(ob))), Q(0)), Q(sum((-1 if ((ob[r] & 3).bit_count() & 1) else 1) for r in sb)))
  pd = 0
  for p, sm in product(s4, range(64)):
    ac = Q(1, 8) + sum((Q(sum((-1 if ((ob[r] & sm).bit_count() & 1) else 1) for r in sb), 8) for ob, sb in ao), Q(0))
    check("pi", ac, Q(1) if (sm & 7) == 0 else Q(0)); pd += 1
  sts = (((Q(1,4),s4[0],0),(Q(1,2),s4[1],11),(Q(1,4),s4[6],29)), ((Q(1,4),s4[0],3),(Q(1,2),s4[8],19),(Q(1,4),s4[15],45)), ((Q(1,4),s4[0],5),(Q(1,2),s4[12],37),(Q(1,4),s4[21],54)))
  ms, dl, op = [], [], []
  for st in sts:
    mts, ps = [rho(o1, p, s) for _, p, s in st], [pr for pr, _, _ in st]
    mi = [[sum((pr * mt[r][c] for pr, mt in zip(ps, mts, strict=True)), Q(0)) for c in range(6)] for r in range(6)]
    ms.append(mi); dl.append([(pr, [[mt[r][c] - mi[r][c] for c in range(6)] for r in range(6)]) for pr, mt in zip(ps, mts, strict=True)])
    op.append(max(sum((abs(x) for x in r), Q(0)) for r in mm(tp(mi), mi)))
  check("nm", mm(ms[0], ms[1]) != mm(ms[1], ms[0]), True)
  sb1, es, pv, ones = ao[0][1], {}, {}, [Q(1)] * 6
  for m in range(8):
    vc = [(p0 * p1 * p2, mv(d0 if (m & 1) else ms[0], mv(d1 if (m & 2) else ms[1], mv(d2 if (m & 4) else ms[2], ones))))
          for p0, d0 in dl[0] for p1, d1 in dl[1] for p2, d2 in dl[2]]
    pv[m], es[m] = vc, sum((pr * sum((x * x for x in v), Q(0)) for pr, v in vc), Q(0)) * Q(1, 6)
  for m1, m2 in product(range(8), repeat=2):
    check("ip", sum((pr * sum((a * b for a, b in zip(v1, v2, strict=True)), Q(0)) for (pr, v1), (_, v2) in zip(pv[m1], pv[m2], strict=True)), Q(0)) * Q(1, 6), es[m1] if m1 == m2 else Q(0))

  def scp(ix, am):
    mp, ep = mm(mm(ms[ix], am), tp(ms[ix])), [[Q(0)] * 6 for _ in range(6)]
    for pr, di in dl[ix]:
      tm = mm(mm(di, am), tp(di))
      for r, c in product(range(6), repeat=2): ep[r][c] += pr * tm[r][c]
    return [[mp[r][c] + Q(1, 4) * ep[r][c] for c in range(6)] for r in range(6)]

  t1 = sum((scp(0, scp(1, scp(2, [[Q(1, 6)] * 6 for _ in range(6)])))[i][i] for i in range(6)), Q(0))
  ti = sum((scp(0, scp(1, scp(2, [[Q(1 if r == c else 0) for c in range(6)] for r in range(6)])))[i][i] for i in range(6)), Q(0))
  check("qi", t1, sum((es[m] * Q(1, 4 ** m.bit_count()) for m in range(8)), Q(0)))
  pl = sum((pv[0][i][0] * (sum((sum((pv[m][i][1][r] for r in sb1), Q(0)) for m in range(8) if m.bit_count() <= 1), Q(0)) ** 2) * Q(1, 6 * len(sb1)) for i in range(len(pv[0]))), Q(0))
  rb = Q(1)
  for g in op: rb *= (1 - Q(3, 4) * (1 - g))
  r2, r4, uc, bc = 0, 0, Q(0), Q(0)
  for m in range(1, 64):
    ps = [[0] * 4 for _ in range(4)]
    for i, (r, c) in enumerate(prs):
      if (m >> i) & 1: ps[r][c] = ps[c][r] = 1
    rk = rk_mod(ps, 2)
    if rk == 2: r2 += 1
    else: check("r4", rk, 4); r4 += 1
    uc, eb = max(uc, Q(1, 1 << rk)), Q(0)
    for u in product((0, 1), repeat=4):
      pu, ii = (Q(1, 4) ** sum(u)) * (Q(3, 4) ** (4 - sum(u))), Q(1)
      for j in range(4):
        if sum(ps[j][i] * u[i] for i in range(4)) & 1: ii *= Q(1, 2)
      eb += pu * ii
    bc = max(bc, eb)
  return len(obs), nv, hk, pd, t1, rb, ti, pl, sum((es[m] for m in range(8) if m.bit_count() <= 1), Q(0)), r2, r4, uc, bc


def bord_qmob():
  def qb(n, k, p):
    if k > n: return Q(0)
    nm, dn = 1, 1
    for i in range(k): nm *= (p ** (n - i) - 1); dn *= (p ** (i + 1) - 1)
    return Q(nm, dn)

  qm, oh = 0, 0
  for p, h in product((2, 3), range(1, 6)):
    for s, k in product(range(h), range(6)):
      vd = qb(k, s, p)
      for j in range(s + 1, h): vd *= Q((p ** j) - (p ** k), (p ** j) - (p ** s))
      mb = qb(k, s, p) * sum((((-1) ** r) * (p ** comb(r, 2)) * qb(k - s, r, p) for r in range(min(h - s, max(0, k - s + 1)))), Q(0))
      check("qv", mb, vd)
      if k < h: check("qh", mb, Q(1 if k == s else 0)); oh += 1
      else: check("qc", mb, ((-1) ** (h - 1 - s)) * (p ** comb(h - s, 2)) * qb(k, s, p) * qb(k - s - 1, h - 1 - s, p)); qm += 1
  prs, mp, md = list(combinations(range(4), 2)), [Q(0)] * 4, [Q(0)] * 3
  for m in range(64):
    m4 = [[0] * 4 for _ in range(4)]
    for i, (r, c) in enumerate(prs):
      if (m >> i) & 1: m4[r][c] = m4[c][r] = 1
    k4, k3 = 4 - rk_mod(m4, 2), 3 - rk_mod([r[:3] for r in m4], 2)
    for l in range(1, 5): mp[l - 1] += qb(k4, l, 2) * Q(1, 64)
    for l in range(1, 4): md[l - 1] += qb(k3, l, 2) * Q(1, 64)
  for l in range(1, 5): check("m4", mp[l - 1], qb(4, l, 2) * Q(1, 1 << (4 * l - (l * (l + 1)) // 2)))
  for l in range(1, 4): check("m3", md[l - 1], qb(3, l, 2) * Q(1, 1 << (4 * l - (l * (l + 1)) // 2)))
  dd, hc, br, dl = 3, 8, 2, 576
  check("dc", 8 * dd * dd * hc, dl)
  l1, l2 = hc - br, 4 * dd * hc
  s1 = max(2 * (dd * hc * k) - l1 * (2 * (k - br + dl) - (l1 + 1)) for k in range(hc, 4 * dd * hc + br + 1))
  s2 = max(2 * (dd * hc * k) - l2 * (2 * (k - br + dl) - (l2 + 1)) for k in range(4 * dd * hc + br + 1, 161))
  return (oh, qm, tuple(mp), tuple(md), Q(s1, 2), Q(s2, 2), Q(-((7 * dl * hc) // 16), 2),
          (1 << 20) - (7 ** 7), (1 << 8) - (3 ** 5), Q(28, 75) - Q(16, 43), Q(42, 115) - Q(4, 11), Q(10, 27) - Q(4, 11))


def compute():
  return {"cv": cv_nof(), "sr": shift_rm2(), "pk": peirce_rk7(), "db": dualbch_r3(), "aq": alt_qchan(), "ba": bord_qmob()}


EXPECTED = {
  "cv": (16, ((11,11,Q(75,2048),Q(1,8)), (15,15,Q(15,4096),Q(1,16))), 4, Q(5,32), Q(35,256)),
  "sr": (8, 48, 63, 3, 8, 17, 10, 6, 13),
  "pk": (72, (1,0,32,0,48), (1,0,24,16,40), 96, 72, 4, (0,2,0,0), (16,16,16), 64, 7, 64),
  "db": (8, 128, 5, 4, Q(7,8), Q(15,16), Q(2,1), Q(40,41), Q(9,41), 3, Q(68,73), Q(27,365), Q(1,16), Q(1,5), Q(1,15), Q(5,11), Q(233,41)),
  "aq": (10, 18, 9, 1536, Q(7489,32768), Q(29,32), Q(33957,32768), Q(91,2304), Q(331,768), 35, 28, Q(1,4), Q(49,64)),
  "ba": (110, 70, (Q(15,8),Q(35,32),Q(15,64),Q(1,64)), (Q(7,8),Q(7,32),Q(1,64)), Q(-1659,1), Q(-57576,1), Q(-1008,1), 225033, 13, Q(4,3225), Q(2,1265), Q(2,297)),
}


def changes(rec, path=()):
  if isinstance(rec, tuple):
    for i, v in enumerate(rec):
      for loc, oth in changes(v, path + (i,)): yield loc, rec[:i] + (oth,) + rec[i + 1:]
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
  for k, t in tests.items(): check(k, t(w), True)
  for lb, (nm, cd) in muts.items(): check(lb, tests[nm](cd), False)
  print("72X | exact checks |", len(tests), "records |", len(muts), "coords")
  print("1 cv rk16", w["cv"][0], "deg23", w["cv"][1], "sh", w["cv"][2:])
  print("1 sr sh", w["sr"][:4], "rm2", w["sr"][4:8], "cnt", w["sr"][8])
  print("1 pk sl", w["pk"][1:5], "alg", w["pk"][5:7], "rk7", w["pk"][7:])
  print("2 db bch", w["db"][:4], "cheb", w["db"][7:12], "stop", w["db"][12:])
  print("3 aq id", w["aq"][:4], "tr", w["aq"][4:9], "caps", w["aq"][9:])
  print("3 ba qm", w["ba"][:2], "ub", w["ba"][4:7], "gains", w["ba"][9:])


if __name__ == "__main__":
  main()
