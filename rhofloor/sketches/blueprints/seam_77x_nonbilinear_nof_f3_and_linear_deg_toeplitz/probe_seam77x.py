"""Seam 77X exact rational checks (v2 post-audit)."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt


def check(n, o, e):
  if o != e:
    raise RuntimeError((n, o, e))


def rk2(rows):
  bas = {}
  for v in rows:
    while v:
      b = v.bit_length() - 1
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
    for j in range(len(v)):
      u = v[j]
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


def ginv(u, d, pl):
  if u == 0:
    return 0
  e, r, b = (1 << d) - 2, 1, u
  while e:
    if e & 1:
      r = gmul(r, b, d, pl)
    b = gmul(b, b, d, pl)
    e >>= 1
  return r


def fwht(vec):
  a, n, step = list(vec), len(vec), 1
  while step < n:
    for i in range(0, n, 2 * step):
      for j in range(i, i + step):
        u, v = a[j], a[j + step]
        a[j], a[j + step] = u + v, u - v
    step <<= 1
  return a


def u2p4(bits):
  return sum(v ** 4 for v in fwht([1 - 2 * b for b in bits]))


def anf_deg(bits, h):
  a = list(bits)
  for i in range(h):
    bit = 1 << i
    for m in range(1 << h):
      if m & bit:
        a[m] ^= a[m ^ bit]
  return max(m.bit_count() for m in range(1 << h) if a[m])


def sd_basis(wd, pl):
  bas, sub = [], [1 << i for i in range(wd)]
  for step in range(wd):
    rem = wd - step
    cands = list(sub) + [sub[i] ^ sub[j] for i in range(len(sub)) for j in range(i + 1, len(sub))]
    for v in cands:
      if gtr(v, wd, pl) != 1:
        continue
      ts = [gtr(gmul(v, s, wd, pl), wd, pl) for s in sub]
      piv = ts.index(1)
      ns = [s ^ sub[piv] if ts[i] else s for i, s in enumerate(sub) if i != piv]
      if rem == 1 or any(gtr(w, wd, pl) == 1 for w in ns):
        bas.append(v)
        sub = ns
        break
  ok = sum(gtr(gmul(bas[i], bas[j], wd, pl), wd, pl) == (i == j) for i in range(wd) for j in range(wd))
  xr = 0
  for b in bas:
    xr ^= b
  check("sd_bas", (ok, xr), (wd * wd, 1))
  return bas


def build_fgv4():
  vp4, up4, bas5 = [(2, 3)], [(0, 2), (1, 3), (0, 1), (0, 3), (1, 2)], sd_basis(5, 37)
  s4 = []
  for x in range(16):
    ue, ve = 0, 0
    for r in range(4):
      ve ^= bas5[r] if (x >> r) & 1 else 0
    for r, (i, j) in enumerate(vp4):
      ve ^= bas5[4 + r] if ((x >> i) & (x >> j) & 1) else 0
    for r, (i, j) in enumerate(up4):
      ue ^= bas5[r] if ((x >> i) & (x >> j) & 1) else 0
    s4.append((ue, ve))
  return [[[gtr(gmul(ux, gmul(vy, vz, 5, 37), 5, 37) ^ gmul(vx, gmul(vy, uz, 5, 37) ^ gmul(uy, gmul(vz, vz, 5, 37), 5, 37), 5, 37), 5, 37) for uz, vz in s4] for uy, vy in s4] for ux, vx in s4]


def bns4(f, n):
  return Q(sum(abs(sum(1 - 2 * (f[x0][y0][z] ^ f[x0][y1][z] ^ f[x1][y0][z] ^ f[x1][y1][z]) for z in range(n))) for x0 in range(n) for x1 in range(n) for y0 in range(n) for y1 in range(n)), n ** 5)


def slice_rks(f, n, rng):
  return ([rk2([sum(f[x][y][z] << z for z in range(n)) for y in range(n)]) for x in rng],
          [rk2([sum(f[x][y][z] << z for z in range(n)) for x in range(n)]) for y in rng],
          [rk2([sum(f[x][y][z] << y for y in range(n)) for x in range(n)]) for z in rng])


def zw_mul(p, q):
  return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0] - p[1] * q[1])


def shared_party_thm11():
  fgv = build_fgv4()
  rx, ry, rz = slice_rks(fgv, 16, range(1, 16))
  check("fgv_0", rk2([sum(fgv[0][y][z] << z for z in range(16)) for y in range(16)]), 0)
  inv_res = []
  for h, pl in ((3, 11), (4, 19), (5, 37)):
    n = 1 << h
    trv = [gtr(ginv(u, h, pl), h, pl) for u in range(n)]
    inv_res.append((sum(trv), rk2([sum(trv[x ^ z] << z for z in range(n)) for x in range(n)]), rk_mod([[2 if trv[x ^ z] else 1 for z in range(n)] for x in range(n)], 3)))
  tr4 = [gtr(ginv(u, 4, 19), 4, 19) for u in range(16)]
  b_inv4 = Q(sum(abs(sum(1 - 2 * (tr4[u] ^ tr4[u ^ a] ^ tr4[u ^ b] ^ tr4[u ^ a ^ b]) for u in range(16))) for a in range(16) for b in range(16)), 4096)
  bd = lambda m: [m ^ (1 << i) for i in range(4) if (m >> i) & 1]
  hom_bad = 0
  for m in range(16):
    d2, ds, sd = 0, 0, 0
    for a in bd(m):
      for b in bd(a):
        d2 ^= 1 << b
      if not (a & 1):
        sd ^= 1 << (a | 1)
    if not (m & 1):
      for a in bd(m | 1):
        ds ^= 1 << a
    hom_bad += d2 != 0 or (ds ^ sd) != (1 << m)
  triv_rks, sep_rks = [], []
  for h in (3, 4):
    n = 1 << h
    tk = {rk2([sum((((x == y) ^ (x == z) ^ (y == z)) << z) for z in range(n)) for x in range(n)]) for y in range(n)}
    check("triv_eq", len(tk), 1)
    triv_rks.append(next(iter(tk)))
    fs = [[[((x == y and x != z and y != (z ^ 1)) ^ (x != y and x == z and y != (z ^ 2)) ^ (x != (y ^ 3) and x != z and y == z)) for z in range(n)] for y in range(n)] for x in range(n)]
    sx, sy, sz = slice_rks(fs, n, range(n))
    check("sep_eq", (len(set(sx)), len(set(sy)), len(set(sz))), (1, 1, 1))
    sep_rks.append((sx[0], sy[0], sz[0]))
  mod3_rks = []
  for h in (3, 4, 5, 6):
    n = 1 << h
    rk = rk2([sum((((x & z).bit_count() % 3 == 0) << z) for z in range(n)) for x in range(n)])
    check("mod3_mob", rk, n - sum(comb(h, 3 * m) for m in range(1, h // 3 + 1)))
    mod3_rks.append(rk)
  f3_4 = [[[int(((x & y).bit_count() + (x & z).bit_count() + (y & z).bit_count()) % 3 == 0) for z in range(16)] for y in range(16)] for x in range(16)]
  m3_dens = Q(sum(f3_4[x][y][z] for x in range(16) for y in range(16) for z in range(16)), 4096)
  p2 = zw_mul((5, 3), (5, 3))
  p4 = zw_mul(p2, p2)
  check("m3_zw", m3_dens, Q(4096 + 2 * p4[0] - p4[1], 3 * 4096))
  m3_ry = [rk2([sum(f3_4[x][y][z] << z for z in range(16)) for x in range(16)]) for y in range(16)]
  return ((min(rx), max(rx), min(ry), max(ry), min(rz), max(rz)), bns4(fgv, 16), tuple(inv_res), b_inv4, hom_bad, tuple(triv_rks), tuple(sep_rks), tuple(mod3_rks), m3_dens, (min(m3_ry), max(m3_ry)))


def nonbilin_collapse_thm12a():
  bad_blk = sum(((a + b + c + a * b + a * c + b * c + a * b * c) % 3) != (a ^ b ^ c) for a, b, c in product((0, 1), repeat=3))
  al, be, ga = 7, 11, 14
  tf = (al & be & ga).bit_count() & 1
  ts = 2 if tf else 1
  id_bad, e1, e2, e3, e4, et = 0, 0, 0, 0, 0, 0
  bap = lambda mk: (1 + ((mk & 1) ^ ((mk >> 1) & 1)) + (((mk >> 2) & 1) ^ ((mk >> 3) & 1))) % 3
  for a in range(16):
    ap = al ^ a
    for b in range(16):
      bp = be ^ b
      for c in range(16):
        cp = ga ^ c
        t1, t2, t3, t4 = (ap & bp & cp).bit_count() & 1, (a & bp & cp).bit_count() & 1, (b & ap & cp).bit_count() & 1, (c & ap & bp).bit_count() & 1
        t5 = ((a & b & cp).bit_count() ^ (a & c & bp).bit_count() ^ (b & c & ap).bit_count() ^ (a & b & c).bit_count()) & 1
        id_bad += (t1 ^ t2 ^ t3 ^ t4 ^ t5) != tf
        p1, p2, p3, p4, p5 = bap(ap & bp & cp), bap(a & bp & cp), bap(b & ap & cp), bap(c & ap & bp), (2 if t5 else 1)
        e1 += p1 != (2 if t1 else 1)
        e2 += p2 != (2 if t2 else 1)
        e3 += p3 != (2 if t3 else 1)
        e4 += p4 != (2 if t4 else 1)
        et += (p1 * p2 * p3 * p4 * p5) % 3 != ts
  ub_gap = Q(49, 256) - Q(et, 4096)
  check("ub_pos", ub_gap > 0, True)
  cv_cmp = []
  for ms in (256, 1024):
    du = isqrt((ms * 7 + 1) // 2) + 1
    ru = sum(comb(ms, r) for r in range(min(ms, 2 * du) + 1))
    bc = (ms + 3) // 4
    db = isqrt((bc * 7 + 1) // 2) + 1
    rb = sum(comb(bc, r) * (15 ** r) for r in range(min(bc, 2 * db) + 1))
    cv_cmp.append((ru.bit_length(), rb.bit_length(), ru.bit_length() - rb.bit_length()))
  r8 = range(8)
  fnb = [[[(x == y and x != z and y != (z ^ 1)) ^ (x != y and x == z and y != (z ^ 2)) ^ ((x ^ y) != 3 and x != z and y == z) ^ (((x & y).bit_count() & 1) and gmul(x, z, 3, 11) in (1, 2, 4, 7) and ((y | z) & 1)) for z in r8] for y in r8] for x in r8]
  rx, ry, rz = slice_rks(fnb, 8, r8)
  return (bad_blk, id_bad, Q(e1, 4096), Q(e2, 4096), Q(e3, 4096), Q(e4, 4096), Q(et, 4096), ub_gap, tuple(cv_cmp), (max(rx), max(ry), max(rz)), bns4(fnb, 8))


def acc6_and_gowers_thm12b():
  bad_m3 = sum((sum((a == u) & (b == v) & (c == (-u - v) % 3) for u in (0, 1, 2) for v in (0, 1, 2)) & 1) != ((a + b + c) % 3 == 0) for a, b, c in product((0, 1, 2), repeat=3))
  c0, cs, bad_m32 = 0, (1, 2, 1), 0
  for q0, q1, q2 in product((0, 1), repeat=3):
    w = (c0 + cs[0] * q0 + cs[1] * q1 + cs[2] * q2) % 3
    r = (1 if q0 == 0 else 2, 1 if q1 == 0 else 2, 1 if q2 == 0 else 2)
    cp0 = (c0 + 2 * sum(cs)) % 3
    w2 = (cp0 * cp0 + sum(c * c for c in cs) + 2 * cp0 * sum(cs[j] * r[j] for j in range(3)) + 2 * (cs[0] * cs[1] * r[0] * r[1] + cs[0] * cs[2] * r[0] * r[2] + cs[1] * cs[2] * r[1] * r[2])) % 3
    bad_m32 += (2 - w2) % 3 != (2 if w == 0 else 1)
  zw_p = lambda e: (1, 0) if (e % 3) == 0 else ((0, 1) if (e % 3) == 1 else (-1, -1))
  bad_w = 0
  for a, b, c in product((0, 1, 2), repeat=3):
    ax, ay = (1, 0) if a == 0 else ((1, 0) if b == 0 else (0, 0))
    for u in (1, 2):
      for v in (1, 2):
        if a == u and b == v:
          px, py = zw_p(u * v * c)
          ax, ay = ax + px, ay + py
    bad_w += (ax, ay) != zw_p(a * b * c)
  mr_bad = sum((zw_p(s)[0] - zw_p(-s)[0], zw_p(s)[1] - zw_p(-s)[1]) != exp for s, exp in ((0, (0, 0)), (1, (1, 2)), (2, (-1, -2))))
  f4, f5 = [gtr(ginv(x, 4, 19), 4, 19) for x in range(16)], [gtr(ginv(x, 5, 37), 5, 37) for x in range(32)]
  u2_4, u3_4 = Q(u2p4(f4), 16 ** 4), Q(sum(u2p4([f4[x] ^ f4[x ^ a] for x in range(16)]) for a in range(16)), 16 ** 5)
  u2_5, u3_5 = Q(u2p4(f5), 32 ** 4), Q(sum(u2p4([f5[x] ^ f5[x ^ a] for x in range(32)]) for a in range(32)), 32 ** 5)
  u4_5 = Q(sum(u2p4([f5[x] ^ f5[x ^ a1] ^ f5[x ^ a2] ^ f5[x ^ a1 ^ a2] for x in range(32)]) for a1 in range(32) for a2 in range(32)), 32 ** 6)
  inv4 = [ginv(u, 4, 19) for u in range(16)]
  check("iso_bij", len(set(inv4)), 16)
  rk_inv3 = rk2([sum(gtr(gmul(inv4[x], inv4[y], 4, 19), 4, 19) << y for y in range(16)) for x in range(16)])
  iso_bad = sum(gtr(gmul(inv4[inv4[x]], inv4[inv4[y]], 4, 19), 4, 19) != gtr(gmul(x, y, 4, 19), 4, 19) for x in range(16) for y in range(16))
  return (bad_m3, bad_m32, comb(4, 2) + 1, bad_w, mr_bad, (anf_deg(f4, 4), anf_deg(f5, 5)), (u2_4, u3_4), (u2_5, u3_5, u4_5), iso_bad, rk_inv3)


def toeplitz_surface_thm21():
  ef_fn = lambda b: b / (3 * b - 1)
  eg_fn = lambda ag, ar, b: Q(1, 1) / (1 + ag + ar * (1 - Q(1, 1) / b))
  ef = (ef_fn(Q(2, 1)), ef_fn(Q(3, 2)), ef_fn(Q(1, 1)))
  es = (eg_fn(Q(1, 2), Q(1, 2), Q(2, 1)), eg_fn(Q(1, 2), Q(1, 2), Q(3, 2)), eg_fn(Q(1, 2), Q(1, 2), Q(1, 1)))
  r, g, k, a = 12, 16, 4, 9
  w_amgm = Q(r * g, a) * (Q(k * (a * 3) * g, a) ** 2) - (r * (k ** 2) * (g ** 3))
  t = 1022
  lv = (t + 1).bit_length()
  check("L10", lv, 10)
  ml, bl, rl, gl, al = t * (lv ** 12), lv ** 8, t * (lv ** 3), t * (lv ** 2), t * (lv ** 6)
  vl = 100 * lv * al
  return (ef, (ef[1] - ef[0], ef[2] - ef[0]), es, w_amgm, Q(rl * bl, ml), Q(vl, ml), Q(gl, al * bl) + Q(100 * vl * gl, al * ml))


def linear_deg_walls_thm22():
  def cv_mod2(a, d, fn):
    lm = [[comb(j, s) & 1 for s in range(d + 1)] for j in range(d + 1)]
    um = [[0] * s + [comb(a, k) & 1 for k in range(d + 1 - s)] for s in range(d + 1)]
    rh, yv, cv = [fn(a + j) & 1 for j in range(d + 1)], [0] * (d + 1), [0] * (d + 1)
    for j in range(d + 1):
      yv[j] = (rh[j] ^ sum(lm[j][s] & yv[s] for s in range(j))) & 1
    for s in range(d, -1, -1):
      cv[s] = (yv[s] ^ sum(um[s][r] & cv[r] for r in range(s + 1, d + 1))) & 1
    for j in range(d + 1):
      check("cv2_id", sum(cv[r] * comb(a + j, r) for r in range(d + 1)) & 1, rh[j])
    return cv
  def sym_stat(ell, a0, d, fn):
    cv = cv_mod2(a0, d, fn)
    er = sum(comb(ell, w) for w in range(ell + 1) if (sum(cv[r] * comb(w, r) for r in range(d + 1)) & 1) != fn(w))
    return (Q(er, 1 << ell), Q((1 << ell) - 2 * er, 1 << ell))
  maj_fn, mod3_fn = lambda l: (lambda w: int(2 * w > l)), lambda w: int(w % 3 == 0)
  s_m5, s_35 = sym_stat(5, 1, 2, maj_fn(5)), sym_stat(5, 1, 2, mod3_fn)
  s_m7, s_37_2, s_37_4 = sym_stat(7, 2, 2, maj_fn(7)), sym_stat(7, 2, 2, mod3_fn), sym_stat(7, 1, 4, mod3_fn)
  cv5 = cv_mod2(1, 2, maj_fn(5))
  p5 = [sum(cv5[r] * comb(x.bit_count(), r) for r in range(3)) & 1 for x in range(32)]
  m5 = [int(2 * x.bit_count() > 5) for x in range(32)]
  xor2_c = Q(sum(1 if (m5[x] ^ m5[y]) == (p5[x] ^ p5[y]) else -1 for x in range(32) for y in range(32)), 1024)
  check("xor2_prod", xor2_c, s_m5[1] * s_m5[1])
  f_sg = [(x & 1) ^ ((x >> 1) & 1) ^ ((x >> 2) & 1) ^ (((x >> 3) & 1) & ((x >> 4) & 1)) for x in range(32)]
  w_sg = fwht([1 - 2 * b for b in f_sg])
  check("sieg_bal", w_sg[0], 0)
  ip3_0 = [w for w in range(64) if (((w & 7) & (w >> 3)).bit_count() & 1) == 0]
  sb_max = max(Q(abs(sum(-1 if ((w & al).bit_count() & 1) else 1 for w in ip3_0)), len(ip3_0)) for al in range(1, 64))
  dnf_res = []
  for c in (2, 3):
    n, fn_c, t0_c, ag_c = 1 << (4 * c), 0, 0, 0
    for w in range(n):
      ip, tor = 0, 0
      for j in range(c):
        bk = (w >> (4 * j)) & 15
        bi = ((bk & 1) & ((bk >> 2) & 1)) ^ (((bk >> 1) & 1) & ((bk >> 3) & 1))
        ip ^= bi
        tor |= bi
      if tor == 0:
        t0_c += 1
        fn_c += ip != 0
      ag_c += tor == ip
    pr0, sc = Q(t0_c, n), Q(2 * ag_c - n, n)
    check("dnf_id", sc, 2 * pr0 - Q(1, 1 << (2 * c)))
    dnf_res.append((fn_c, pr0, sc))
  v1, v2 = 64, 1024
  s1, s2 = v1 * (v1.bit_length() ** 2), v2 * (v2.bit_length() ** 2)
  g1 = sum(comb(v1 - 1, j) for j in range(5)) - 1 - 3 * s1 * (4 * s1).bit_length()
  g2 = sum(comb(v2 - 1, j) for j in range(6)) - 1 - 3 * s2 * (4 * s2).bit_length()
  return (s_m5, s_35, s_m7, s_37_2, s_37_4, xor2_c, (min(m.bit_count() for m in range(32) if w_sg[m]) - 1, anf_deg(f_sg, 5)), (len(ip3_0), sb_max), tuple(dnf_res), g1, g2)


def stop_f2gkk_thm31():
  def isig(aset, hh, d, p):
    cl = [sum(1 << i for i in s) for j in range(d + 1) for s in combinations(range(hh), j)]
    md, mm = [m for m in cl if m.bit_count() <= d], [m for m in cl if m.bit_count() <= d - 1]
    def ns(mons):
      mat = [[int((x & m) == m) for m in mons] for x in aset]
      nr, nc, pc, r = len(mat), len(mons), [], 0
      for c in range(nc):
        piv = next((i for i in range(r, nr) if mat[i][c] % p != 0), None)
        if piv is None:
          continue
        mat[r], mat[piv] = mat[piv], mat[r]
        iv = pow(mat[r][c], -1, p)
        mat[r] = [(val * iv) % p for val in mat[r]]
        for i in range(nr):
          if i != r and mat[i][c] != 0:
            f = mat[i][c]
            mat[i] = [(mat[i][j] - f * mat[r][j]) % p for j in range(nc)]
        pc.append(c)
        r += 1
      ps = set(pc)
      return [[1 if k == fc else ((-mat[pc.index(k)][fc]) % p if k in ps else 0) for k in range(nc)] for fc in range(nc) if fc not in ps]
    n1, n2 = ns(mm), ns(md)
    idx, grows = {m: i for i, m in enumerate(md)}, []
    for g in n1:
      v0 = [0] * len(md)
      for j, c in enumerate(g):
        if c:
          v0[idx[mm[j]]] = c
      grows.append(v0)
      for i in range(hh):
        vi, bit = [0] * len(md), 1 << i
        for j, c in enumerate(g):
          if c and (mm[j] | bit) in idx:
            vi[idx[mm[j] | bit]] = (vi[idx[mm[j] | bit]] + c) % p
        grows.append(vi)
    return (len(n1), len(n2) - rk_mod(grows, p))
  shat = []
  for k in range(1, 7):
    al = (1 << k) - 1
    aset = [x for x in range(64) if ((x & al).bit_count() & 1) == 0]
    i1, del2 = isig(aset, 6, 2, 3)
    _, del3 = isig(aset, 6, 3, 3)
    m = (k + 1) // 2
    check("shat_f", (i1, del2, del3), (comb(2 * m - 1, m - 1) if m == 1 else 0, comb(2 * m - 1, m - 1) if m == 2 else 0, comb(2 * m - 1, m - 1) if m == 3 else 0))
    shat.append((i1, del2, del3))
  fgv = build_fgv4()
  ag1, ag0 = [x for x in range(16) if fgv[x][3][15] == 1], [x for x in range(16) if fgv[x][3][15] == 0]
  check("gv_fibs", (len(ag1), len(ag0)), (10, 6))
  pmap = [((1 ^ fgv[x][3][15]) << 3) | (x & 7) for x in range(16)]
  check("pmap_tr", sum(gtr(pmap[x], 4, 19) != (1 ^ fgv[x][3][15]) for x in range(16)), 0)
  fg_rk = rk2([sum(gtr(gmul(pmap[x], y, 4, 19), 4, 19) << y for y in range(16)) for x in range(16)])
  a_rk2 = [x for x in range(16) if (gtr(gmul(2, x, 4, 19), 4, 19) & gtr(gmul(4, x, 4, 19), 4, 19)) == 0]
  a_gold = [x for x in range(32) if gtr(gmul(x, gmul(x, x, 5, 37), 5, 37), 5, 37) == 1]
  a_inv6 = [x for x in range(64) if gtr(ginv(x, 6, 67), 6, 67) == 0]
  z_ce = [w for w in range(64) if (((w >> 4) & 1) & ((w >> 2) & 1)) ^ ((1 ^ ((w >> 4) & 1)) & ((w >> 3) & 1) & (w & 1)) == 0]
  z_tril = [(x << 4) | (y << 2) | z for x in range(4) for y in range(4) for z in range(4) if gtr(gmul(x, gmul(y, z, 2, 7), 2, 7), 2, 7) == 0]
  m12 = [sum(1 << i for i in s) for j in range(3) for s in combinations(range(12), j)]
  gv_z12 = [sum(int((w & m) == m) << idx for idx, m in enumerate(m12)) for x in range(16) for y in range(16) for z in range(16) if fgv[x][y][z] == 0 for w in ((x << 8) | (y << 4) | z,)]
  a_hyp, b2 = [x for x in range(16) if (x & 1) == 0], [x for x in range(16) if x.bit_count() <= 2]
  return (tuple(shat), (isig(ag1, 4, 2, 2), isig(ag0, 4, 2, 2), isig(ag1 + [ag0[0]], 4, 2, 2), fg_rk), (isig(a_rk2, 4, 2, 2), isig(a_gold, 5, 2, 2), isig(a_inv6, 6, 2, 2)), (len(z_ce), isig(z_ce, 6, 2, 2), isig(z_tril, 6, 2, 2), isig(list(range(63)), 6, 2, 2), (len(gv_z12), rk2(gv_z12))), (len(b2), isig(a_hyp, 4, 2, 2), isig(sorted(set(a_hyp) | set(b2)), 4, 2, 2)))


def compute():
  return {"sp": shared_party_thm11(), "nb": nonbilin_collapse_thm12a(), "ac": acc6_and_gowers_thm12b(), "tz": toeplitz_surface_thm21(), "ld": linear_deg_walls_thm22(), "st": stop_f2gkk_thm31()}


EXPECTED = {
  "sp": ((10, 10, 10, 10, 10, 10), Q(4631, 16384), ((4, 4, 4), (8, 8, 10), (16, 16, 25)), Q(11, 32), 0, (7, 15), ((8, 8, 8), (16, 16, 16)), (7, 12, 22, 43), Q(1165, 4096), (12, 16)),
  "nb": (0, 0, Q(49, 1024), Q(49, 1024), Q(49, 1024), Q(49, 1024), Q(369, 2048), Q(23, 2048), ((198, 178, 20), (530, 432, 98)), (8, 8, 8), Q(941, 2048)),
  "ac": (0, 0, 7, 0, 0, (3, 4), (Q(5, 32), Q(11, 32)), (Q(1, 16), Q(23, 128), Q(197, 512)), 0, 4),
  "tz": ((Q(2, 5), Q(3, 7), Q(1, 2)), (Q(1, 35), Q(1, 10)), (Q(4, 7), Q(3, 5), Q(2, 3)), 0, Q(1, 10), Q(1, 1000), Q(10000001, 1000000000000)),
  "ld": ((Q(1, 16), Q(7, 8)), (Q(5, 32), Q(11, 16)), (Q(1, 8), Q(3, 4)), (Q(37, 128), Q(27, 64)), (Q(9, 128), Q(55, 64)), Q(49, 64), (2, 2), (36, Q(1, 9)), ((0, Q(25, 64), Q(23, 32)), (0, Q(125, 512), Q(121, 256))), 505680, 9291357364223),
  "st": (((1, 0, 0), (1, 0, 0), (0, 3, 0), (0, 3, 0), (0, 0, 10), (0, 0, 10)), ((0, 1), (0, 5), (0, 0), 4), ((0, 1), (0, 1), (0, 0)), (40, (0, 1), (0, 0), (0, 0), (2480, 79)), (11, (1, 0), (0, 0))),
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
  print("77X | exact checks |", len(tests), "records |", len(muts), "coords")
  print("1 sp", w["sp"][:5], w["sp"][5:])
  print("2 nb", w["nb"][:6], w["nb"][6:])
  print("3 ac", w["ac"][:5], w["ac"][5:])
  print("4 tz", w["tz"][:4], w["tz"][4:])
  print("5 ld", w["ld"][:5], w["ld"][5:])
  print("6 st", w["st"][:3], w["st"][3:])


if __name__ == "__main__":
  main()
