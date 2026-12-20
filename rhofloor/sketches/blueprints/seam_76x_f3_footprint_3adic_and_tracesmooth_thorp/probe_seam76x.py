"""Seam 76X exact rational checks."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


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


def cv_solve(a, d, rhs_fn):
  lm = [[comb(j, s) for s in range(d + 1)] for j in range(d + 1)]
  um = [[0] * s + [comb(a, k) for k in range(d + 1 - s)] for s in range(d + 1)]
  rh = [rhs_fn(a + j) for j in range(d + 1)]
  yv, cv = [0] * (d + 1), [0] * (d + 1)
  for j in range(d + 1):
    yv[j] = rh[j] - sum(lm[j][s] * yv[s] for s in range(j))
  for s in range(d, -1, -1):
    cv[s] = yv[s] - sum(um[s][r] * cv[r] for r in range(s + 1, d + 1))
  for j in range(d + 1):
    check("cv_id", sum(cv[r] * comb(a + j, r) for r in range(d + 1)), rh[j])
  return cv


def rk_off(am, h):
  return min(rk2([am[i] ^ (((d >> i) & 1) << i) for i in range(h)]) for d in range(1 << h))


def self_dual_basis(wd, pl):
  basis, sub = [], [1 << i for i in range(wd)]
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
        basis.append(v)
        sub = ns
        break
  sd_ok = sum(1 for i in range(wd) for j in range(wd) if gtr(gmul(basis[i], basis[j], wd, pl), wd, pl) == (1 if i == j else 0))
  xr = 0
  for b in basis:
    xr ^= b
  check("sd_bas", (sd_ok, xr), (wd * wd, 1))
  return basis


def grobner_kk_thm11():
  bw_bad = 0
  for r in range(5):
    for x in range(16):
      for y in range(16):
        z = x ^ y
        rhs = 0
        for j in range(r + 1):
          cf = (pow(2, r - j, 3) * comb(4 - j, r - j)) % 3
          ss = sum(2 if ((z & sum(1 << i for i in t)).bit_count() & 1) else 1 for t in combinations(range(4), j))
          rhs = (rhs + cf * ss) % 3
        if comb(z.bit_count(), r) % 3 != rhs:
          bw_bad += 1
  cols = [sum(1 << i for i in s) for j in range(7) for s in combinations(range(6), j)]
  def g_pivs(aset, p):
    bas, pivs = {}, []
    for m in cols:
      v = [1 if (x & m) == m else 0 for x in aset]
      for j in range(len(v)):
        u = v[j]
        if u:
          if j not in bas:
            iv = pow(u, -1, p)
            bas[j] = [(z * iv) % p for z in v]
            pivs.append(m)
            break
          v = [(z - u * y) % p for z, y in zip(v, bas[j], strict=True)]
    ps = set(pivs)
    ns = sum(1 for s in pivs for i in range(6) if ((s >> i) & 1) and (s ^ (1 << i)) not in ps)
    return len(pivs), ns, sum(1 for s in pivs if s.bit_count() <= 2)
  a40, a58 = list(range(24, 64)), list(range(6, 64))
  p3, p2 = g_pivs(a40, 3), g_pivs(a40, 2)
  mons2 = [m for m in cols if m.bit_count() <= 2]
  mons3 = [m for m in cols if m.bit_count() <= 3]
  k2 = [[sum(2 if (((x ^ y) & m).bit_count() & 1) else 1 for m in mons2) % 3 for y in range(64)] for x in range(64)]
  k3 = [[sum(2 if (((x ^ y) & m).bit_count() & 1) else 1 for m in mons3) % 3 for y in range(64)] for x in range(64)]
  k_val = lambda w: sum(sum(((-1) ** t) * comb(w, t) * comb(6 - w, j - t) for t in range(j + 1)) for j in range(4)) % 3
  cv3 = cv_solve(2, 2, k_val)
  k3_ap = [[sum(cv3[r] * comb((x ^ y).bit_count(), r) for r in range(3)) % 3 for y in range(64)] for x in range(64)]
  err3 = sum(1 for x in range(64) for y in range(64) if k3_ap[x][y] != k3[x][y])
  r60 = Q(comb(55, 4), comb(60, 4))
  return (bw_bad, p3, p2, rk_mod(k2, 3), rk_mod([[k2[x][y] for y in a40] for x in a40], 3), rk_mod(k3, 3), rk_mod([[k3[x][y] for y in a58] for x in a58], 3), rk_mod(k3_ap, 3), Q(err3, 4096), r60 - Q(17, 27), 2 * r60 - 1 - Q(7, 27))


def ganz_veronese_thm12():
  z1 = sum(1 for la, ga, u, v in product(range(4), repeat=4) if gmul(la, v, 2, 7) == 0 and (gmul(la, u, 2, 7) ^ gmul(ga, gmul(v, v, 2, 7), 2, 7)) == 0)
  z2 = sum(1 for la, lb, ga, gb, ua, ub, va, vb in product(range(4), repeat=8) if gmul(la, va, 2, 7) == 0 and gmul(lb, vb, 2, 7) == 0 and (gmul(la, ua, 2, 7) ^ gmul(ga, vb, 2, 7)) == 0 and (gmul(lb, ub, 2, 7) ^ gmul(gb, va, 2, 7)) == 0)
  check("ganz_f", (z1, z2), (3 * 16 - 2 * 4, 2 * 1024 + 3 * 256 - 6 * 64 + 2 * 16))
  def uut_pairs(h):
    hh = h // 2
    rp = [(i, j) for i in range(hh, h) for j in range(i + 1, h)]
    lp = [(i, j) for i in range(hh) for j in range(i + 1, hh)]
    dlr = [(i, i + hh) for i in range(hh)]
    llr = [(i, j + hh) for i in range(hh) for j in range(i)]
    ulr = [(i, j + hh) for i in range(hh) for j in range(i + 1, hh)]
    vp = rp + lp[:len(lp) - hh // 2]
    up = dlr + lp[len(lp) - hh // 2:] + ulr[:hh // 2] + llr + ulr[hh // 2:]
    check("uut_sz", (len(vp), len(up), len(set(vp) | set(up))), (h * (h + 1) // 4 - h, h * (h + 1) // 4, comb(h, 2)))
    return vp, up
  vp4, up4 = uut_pairs(4)
  bas5 = self_dual_basis(5, 37)
  def split4(x):
    ue, ve = 0, 0
    for r in range(4):
      if (x >> r) & 1:
        ve ^= bas5[r]
    for r, (i, j) in enumerate(vp4):
      if ((x >> i) & 1) and ((x >> j) & 1):
        ve ^= bas5[4 + r]
    for r, (i, j) in enumerate(up4):
      if ((x >> i) & 1) and ((x >> j) & 1):
        ue ^= bas5[r]
    return ue, ve
  s4 = [split4(x) for x in range(16)]
  min_sp, min_alt, min_off, min_dist, f3_rks = 6, 4, 4, 16, []
  for z in range(1, 16):
    uz, vz = s4[z]
    alts, dset, ma, mo = [], set(), 0, 0
    mat = [[0] * 16 for _ in range(16)]
    for y in range(16):
      uy, vy = s4[y]
      c1 = gmul(vy, vz, 5, 37)
      c2 = gmul(vy, uz, 5, 37) ^ gmul(uy, gmul(vz, vz, 5, 37), 5, 37)
      am, vec, msk = [0] * 4, [], 0
      for idx, (i, j) in enumerate(up4):
        b = gtr(gmul(bas5[idx], c1, 5, 37), 5, 37)
        vec.append(b)
        if b:
          am[i] |= 1 << j
          am[j] |= 1 << i
          msk |= 1 << idx
      for idx, (i, j) in enumerate(vp4):
        b = gtr(gmul(bas5[4 + idx], c2, 5, 37), 5, 37)
        vec.append(b)
        if b:
          am[i] |= 1 << j
          am[j] |= 1 << i
          msk |= 1 << (5 + idx)
      alts.append(vec)
      dset.add(msk)
      ma, mo = max(ma, rk2(am)), max(mo, rk_off(am, 4))
      for x in range(16):
        ux, vx = s4[x]
        mat[x][y] = 2 if gtr(gmul(ux, c1, 5, 37) ^ gmul(vx, c2, 5, 37), 5, 37) else 1
    check("gv_00", mat[0][0], 1)
    min_sp, min_alt, min_off, min_dist = min(min_sp, rk_mod(alts, 2)), min(min_alt, ma), min(min_off, mo), min(min_dist, len(dset))
    f3_rks.append(rk_mod(mat, 3))
  def check_uut(h):
    vp, up = uut_pairs(h)
    hh, ys = h // 2, (1 << (h // 2)) - 1
    vv = [((ys >> i) & 1) for i in range(h)] + [(((ys >> i) & 1) & ((ys >> j) & 1)) for i, j in vp]
    check("uut_v", sum(vv[:h]), hh)
    uv = [(((ys >> i) & 1) & ((ys >> j) & 1)) for i, j in up]
    check("uut_u", sum(uv), hh // 2)
    am = [0] * h
    for idx, (i, j) in enumerate(up):
      if vv[idx]:
        am[i] |= 1 << j
        am[j] |= 1 << i
    for idx, (i, j) in enumerate(vp):
      if vv[h + idx] ^ uv[h + idx]:
        am[i] |= 1 << j
        am[j] |= 1 << i
    lr = [am[i] >> hh for i in range(hh)]
    rr_nz = sum(1 for i in range(hh, h) if (am[i] >> hh) != 0)
    ut_bad = sum(1 for i in range(hh) if ((lr[i] >> i) & 1) != 1) + sum(1 for i in range(hh) for j in range(i) if ((lr[i] >> j) & 1) != 0)
    return (ut_bad, rr_nz, rk2(am), rk2(lr), rk_off(am, h))
  u4, u8 = check_uut(4), check_uut(8)
  h3 = [[2 if ((u & v).bit_count() & 1) else 1 for v in range(8)] for u in range(8)]
  h3_ap = [[(1 + (u & v).bit_count()) % 3 for v in range(8)] for u in range(8)]
  err_h3 = Q(sum(1 for u in range(8) for v in range(8) if h3_ap[u][v] != h3[u][v]), 64)
  cube3 = lambda t: gmul(t, gmul(t, t, 3, 11), 3, 11)
  pxy = [[cube3(x ^ gmul(x, y, 3, 11)) for y in range(8)] for x in range(8)]
  qyz = [[gmul(y, z, 3, 11) ^ z for z in range(8)] for y in range(8)]
  tot_e, min_e = 0, 512
  for a0, b0 in product(range(8), repeat=2):
    ec = 0
    for x in range(8):
      for y in range(8):
        p = pxy[x][y]
        for z in range(8):
          q = qyz[y][z]
          tv = 2 if ((p & q).bit_count() & 1) else 1
          sg = ((a0 & b0).bit_count() + (p & b0).bit_count() + (a0 & q).bit_count()) & 1
          if (((2 if sg else 1) * h3_ap[p ^ a0][q ^ b0]) % 3) != tv:
            ec += 1
    tot_e += ec
    min_e = min(min_e, ec)
  return (z1, z2, min_sp, min_alt, min_off, min_dist, f3_rks[14], (min(f3_rks), max(f3_rks)), u4, u8, rk_mod(h3_ap, 3), err_h3, Q(tot_e, 64 * 512), Q(min_e, 512))


def barriers_b8_prop13():
  h4 = [[1 if ((x & y).bit_count() & 1) == 0 else -1 for y in range(16)] for x in range(16)]
  z_cv = [[0] * 16 for _ in range(16)]
  for y in range(16):
    w = y.bit_count()
    cv = cv_solve(max(0, (w // 2) - 1) if w > 2 else 0, 2, lambda n: -1 if (n & 1) else 1)
    for x in range(16):
      z_cv[x][y] = sum(cv[d] * comb((x & y).bit_count(), d) for d in range(3))
  ham_e = sum(1 for x in range(16) for y in range(16) if z_cv[x][y] != h4[x][y])
  frob_e = sum((z_cv[x][y] - h4[x][y]) ** 2 for x in range(16) for y in range(16))
  max_e = max(abs(z_cv[x][y] - h4[x][y]) for x in range(16) for y in range(16))
  f9_m = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
  f9_a = lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
  def f9_p(x, e):
    r = (1, 0)
    for _ in range(e):
      r = f9_m(r, x)
    return r
  q_bad = sum(1 for x, y, z in product((0, 1), repeat=3) if f9_a(f9_m((2, 2), f9_p((0, 2), x + y + z)), f9_m((2, 1), f9_p((0, 1), x + y + z))) != (2 if ((x * y + x * z + y * z) & 1) else 1, 0))
  hyps = [v for v in product((0, 1, 2), repeat=4) if any(v) and next(x for x in v if x) == 1]
  inv_m = [m for m in product((0, 1, 2), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % 3 != 0]
  fl_ok = sum(1 for hp in hyps if any(sum(a * b for a, b in zip(hp, m, strict=True)) % 3 == 0 for m in inv_m))
  # 2x3 grid state sum over F_3 (q=2 spins s_0..s_5, 7 edges: L={0-3,0-1,3-4} vs R={1-4,1-2,4-5,2-5}, cut={1,4} size 2 -> rk <= 2^2 = 4 < 8!)
  gmat = [[0] * 16 for _ in range(8)]
  for lx in range(8):
    e0, e1, e2 = lx & 1, (lx >> 1) & 1, (lx >> 2) & 1
    for rx in range(16):
      e3, e4, e5, e6 = rx & 1, (rx >> 1) & 1, (rx >> 2) & 1, (rx >> 3) & 1
      tot = 0
      for s in product((0, 1), repeat=6):
        w = 1
        for sa, sb, xe in ((s[0], s[3], e0), (s[0], s[1], e1), (s[3], s[4], e2), (s[1], s[4], e3), (s[1], s[2], e4), (s[4], s[5], e5), (s[2], s[5], e6)):
          w = (w * (1 + xe * (sa + 2 * sb + sa * sb))) % 3
        tot = (tot + w) % 3
      gmat[lx][rx] = tot
  return (rk_mod([[v % 3 for v in rw] for rw in z_cv], 3), Q(ham_e, 256), frob_e, max_e, q_bad, len(hyps), fl_ok, rk_mod(gmat, 3), 2 ** 2)


def trace_smooth_thorp_thm21():
  dtv_s2, eop_s2 = Q(1, 2), Q(1, 1)
  ep = Q(1, 243)
  ep2 = ep * ep
  rad_m = []
  for dl in (Q(1, 3), Q(1, 2), Q(2, 3), Q(7, 8)):
    ub = dl + ep2 * min(Q(1), (1 - dl) / dl)
    gap = (ub - dl / 2) ** 2 - ((dl * dl) / 4 + ep2 * (1 - dl)) if dl >= Q(1, 2) else ((dl * dl) / 4 + ep2 * (1 - dl)) - (dl / 2 + ep2) ** 2
    check("rad_pos", gap >= 0, True)
    rad_m.append(gap)
  aq_75, aq_76 = Q(7, 12), Q(1, 3) + ep2
  opt_bd = lambda m, d0, g: ((1 - g) ** (m - d0)) * (g ** d0) * Q(m ** m, (d0 ** d0) * ((m - d0) ** (m - d0)))
  kl_75, kl_76 = opt_bd(4, 1, 1 - aq_75), opt_bd(4, 1, 1 - aq_76)
  ep8_2 = Q(1, 8 ** 10)
  g1_new, g1_74 = Q(1, 8) - Q(1, 7) * ep8_2, Q(3, 64)
  return (dtv_s2, eop_s2, tuple(rad_m), aq_76, aq_75 - aq_76, kl_75, kl_76, g1_new - g1_74, Q(1, 8) + ep8_2, Q(1, 28) + ep8_2, (Q(comb(7, 7), comb(8, 7)), Q(comb(6, 7), comb(8, 7)), Q(comb(2, 2), comb(8, 2))))


def toeplitz_lock_thm22():
  gset = {0, 1, 2, 3}
  p_subs, r_subs = list(combinations(range(8), 3)), list(combinations(range(8), 4))
  ep_hit = Q(sum(len(gset.intersection(p)) for p in p_subs), len(p_subs))
  er_hit = Q(sum(len(gset.intersection(r)) for r in r_subs), len(r_subs))
  check("hyp_ex", (ep_hit, er_hit), (Q(3 * 4, 8), Q(4 * 4, 8)))
  amgm_gap = (Q(12 * 16, 4) * Q(8 * 16 * 16, 4)) - (12 * 8 * 16 * 16)
  maj3 = lambda a, b, c: (a & b) ^ (a & c) ^ (b & c)
  bx_err = sum(1 for x in range(64) if (((1 if (((x & 1) + ((x >> 1) & 1) + ((x >> 2) & 1)) >= 2) else 0) ^ (1 if ((((x >> 3) & 1) + ((x >> 4) & 1) + ((x >> 5) & 1)) >= 2) else 0)) != (maj3(x & 1, (x >> 1) & 1, (x >> 2) & 1) ^ maj3((x >> 3) & 1, (x >> 4) & 1, (x >> 5) & 1))))
  return (len(p_subs), ep_hit, len(r_subs), er_hit, amgm_gap, bx_err, Q(2, 5), Q(4, 7), Q(1, 2) - Q(2, 5))


def frobcube_and_t9_thm31_prop32():
  def gold_audit(a, pl):
    cubes = [gmul(u, gmul(u, u, a, pl), a, pl) for u in range(1 << a)]
    rks = set()
    for c in range(1, 1 << a):
      am = [0] * a
      for i, j in combinations(range(a), 2):
        ei, ej = 1 << i, 1 << j
        if gtr(gmul(c, gmul(gmul(ei, ei, a, pl), ej, a, pl) ^ gmul(ei, gmul(ej, ej, a, pl), a, pl), a, pl), a, pl):
          am[i] |= 1 << j
          am[j] |= 1 << i
      rks.add(rk2(am))
    check("gold_rk", rks, {a - 1})
    inv_c = {cubes[u]: u for u in range(1, 1 << a)}
    rad_bad, max_p1 = 0, Q(0)
    for w in range(1, 1 << a):
      wl = [u for u in range(1 << a) if ((u & w).bit_count() & 1) == 0]
      for c in range(1, 1 << a):
        rc = next(u for u in range(1, 1 << a) if gmul(c, cubes[u], a, pl) == 1)
        check("tr_rc", gtr(gmul(c, cubes[rc], a, pl), a, pl), 1)
        c0 = sum(1 for u in wl if gtr(gmul(c, cubes[u], a, pl), a, pl) == 0)
        if ((rc & w).bit_count() & 1) == 0 and c0 * 2 != len(wl):
          rad_bad += 1
        max_p1 = max(max_p1, Q(max(c0, len(wl) - c0), len(wl)))
    return (gtr(1, a, pl), len(inv_c), rad_bad, max_p1)
  g3, g5 = gold_audit(3, 11), gold_audit(5, 37)
  c3 = [gmul(u, gmul(u, u, 3, 11), 3, 11) for u in range(8)]
  c5 = [gmul(u, gmul(u, u, 5, 37), 5, 37) for u in range(32)]
  max_p5_2, h5_2 = Q(0), 0
  for w1, w2 in ((1, 2), (1, 4), (3, 5), (7, 11)):
    for b2 in (0, 1):
      wl = [u for u in range(32) if ((u & w1).bit_count() & 1) == 0 and ((u & w2).bit_count() & 1) == b2]
      check("aff0", 0 in wl, b2 == 0)
      for c in range(1, 32):
        c0 = sum(1 for u in wl if gtr(gmul(c, c5[u], 5, 37), 5, 37) == 0)
        pr = Q(max(c0, len(wl) - c0), len(wl))
        max_p5_2 = max(max_p5_2, pr)
        if pr == Q(3, 4):
          h5_2 += 1
  sh3 = sum(1 for v in range(1, 8) if gtr(c3[0], 3, 11) == gtr(c3[v], 3, 11))
  sh5 = sum(1 for v1 in range(1, 32) for v2 in range(v1 + 1, 32) if len({gtr(c5[u], 5, 37) for u in (0, v1, v2, v1 ^ v2)}) == 1)
  w_sub = [u for u in range(8) if (u & 1) == ((u >> 1) & 1)]
  ml1, mf1, mf2 = Q(0), Q(0), Q(0)
  for b0, b1 in product(range(8), repeat=2):
    if b0 == 0 and b1 == 0:
      continue
    r, cl, cf = rk2([b0, b1]), {}, {}
    for u in w_sub:
      kl = (gtr(gmul(b0, u, 3, 11), 3, 11), gtr(gmul(b1, u, 3, 11), 3, 11))
      kf = (gtr(gmul(b0, c3[u], 3, 11), 3, 11), gtr(gmul(b1, c3[u], 3, 11), 3, 11))
      cl[kl], cf[kf] = cl.get(kl, 0) + 1, cf.get(kf, 0) + 1
    pl, pf = Q(max(cl.values()), 4), Q(max(cf.values()), 4)
    if r == 1:
      ml1, mf1 = max(ml1, pl), max(mf1, pf)
    else:
      mf2 = max(mf2, pf)
  m7 = [[(-1 if gtr(gmul(next(t for t in range(1, 8) if gmul(c3[la], t, 3, 11) == 1), c3[u], 3, 11), 3, 11) else 1) for u in range(1, 8)] for la in range(1, 8)]
  gram_bad = sum(1 for i in range(7) for j in range(7) if sum(m7[k][i] * m7[k][j] for k in range(7)) != (7 if i == j else -1))
  s_adv = [u for u in range(8) if gtr(c3[u], 3, 11) == 0]
  adv_p = Q(sum(1 for u in s_adv if gtr(c3[u], 3, 11) == 0), len(s_adv))
  def gor(m):
    vs = [1 if x.bit_count() >= 2 else 0 for x in range(1 << m)]
    mu = Q(sum(vs), 1 << m)
    mui = Q(sum(vs[x] for x in range(1 << m) if (x.bit_count() & 1) == 0), 1 << (m - 1))
    vh = Q(sum(vs[x] * (-1 if (x.bit_count() & 1) else 1) for x in range(1 << m)), 1 << m)
    check("gor_id", mui - mu, vh)
    return (mu, mui, vh)
  m5_bad = sum(1 for x in range(32) if (comb(5 - x.bit_count(), 2) >= 3) != (x.bit_count() <= 2))
  m5_top = Q(sum((1 if x.bit_count() <= 2 else -1) * (-1 if (x.bit_count() & 1) else 1) for x in range(32)), 32)
  return (g3, g5, (max_p5_2, h5_2), (sh3, sh5), (ml1, mf1, mf2), gram_bad, (len(s_adv), adv_p), gor(3), gor(4), (m5_bad, m5_top))


def compute():
  return {"gk": grobner_kk_thm11(), "gv": ganz_veronese_thm12(), "b8": barriers_b8_prop13(), "ts": trace_smooth_thorp_thm21(), "tz": toeplitz_lock_thm22(), "fc": frobcube_and_t9_thm31_prop32()}


EXPECTED = {
  "gk": (0, (40, 0, 20), (40, 0, 20), 22, 19, 42, 42, 22, Q(7, 32), Q(61246, 877743), Q(122492, 877743)),
  "gv": (40, 2464, 6, 4, 3, 16, 16, (15, 16), (0, 0, 4, 2, 2), (0, 0, 8, 4, 5), 4, Q(5, 32), Q(5, 32), Q(35, 256)),
  "b8": (11, Q(5, 128), 640, 8, 0, 40, 40, 4, 4),
  "ts": (Q(1, 2), Q(1, 1), (Q(19682, 3486784401), Q(1, 3486784401), Q(1, 13947137604), Q(1, 170852435649)), Q(19684, 59049), Q(59045, 236196), Q(1715, 2187), Q(76858214334378229760, 328256967394537077627), Q(587202559, 7516192768), Q(134217729, 1073741824), Q(268435463, 7516192768), (Q(1, 8), Q(0, 1), Q(1, 28))),
  "tz": (56, Q(3, 2), 70, Q(2, 1), Q(0, 1), 0, Q(2, 5), Q(4, 7), Q(1, 10)),
  "fc": ((1, 7, 0, Q(3, 4)), (1, 31, 0, Q(5, 8)), (Q(3, 4), 96), (3, 45), (Q(1, 1), Q(3, 4), Q(1, 2)), 0, (4, Q(1, 1)), (Q(1, 2), Q(3, 4), Q(1, 4)), (Q(11, 16), Q(7, 8), Q(3, 16)), (0, Q(3, 8))),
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
  print("76X | exact checks |", len(tests), "records |", len(muts), "coords")
  print("1 gk", w["gk"][:5], w["gk"][5:])
  print("2 gv", w["gv"][:8], w["gv"][8:])
  print("2 b8", w["b8"][:5], w["b8"][5:])
  print("3 ts", w["ts"][:6], w["ts"][6:])
  print("4 tz", w["tz"][:5], w["tz"][5:])
  print("5 fc", w["fc"][:5], w["fc"][5:])


if __name__ == "__main__":
  main()
