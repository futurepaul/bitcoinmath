"""Seam 74X exact rational checks."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb


def check(n, o, e):
  if o != e:
    raise ValueError((n, o, e))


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
    if pv is None:
      return Q(0)
    if pv != c:
      a[c], a[pv], sg = a[pv], a[c], -sg
    for r in range(c + 1, n):
      if a[r][c]:
        f = a[r][c] / a[c][c]
        a[r][c:] = [a[r][j] - f * a[c][j] for j in range(c, n)]
  out = Q(sg)
  for i in range(n):
    out *= a[i][i]
  return out


def sylvester(mat):
  return [det_q([[mat[i][j] for j in range(k)] for i in range(k)]) for k in range(1, len(mat) + 1)]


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


def nu2(x, h):
  out, idx = 0, 0
  for i in range(h):
    if (x >> i) & 1:
      out |= 1 << idx
    idx += 1
  for i in range(h):
    for j in range(i + 1, h):
      if ((x >> i) & 1) and ((x >> j) & 1):
        out |= 1 << idx
      idx += 1
  return out


def cv_coeffs(a, d):
  lm = [[comb(j, s) for s in range(d + 1)] for j in range(d + 1)]
  um = [[0] * s + [comb(a, k) for k in range(d + 1 - s)] for s in range(d + 1)]
  rh = [-1 if ((a + j) & 1) else 1 for j in range(d + 1)]
  yv, cv = [0] * (d + 1), [0] * (d + 1)
  for j in range(d + 1):
    yv[j] = rh[j] - sum(lm[j][s] * yv[s] for s in range(j))
  for s in range(d, -1, -1):
    cv[s] = yv[s] - sum(um[s][r] * cv[r] for r in range(s + 1, d + 1))
  for j in range(d + 1):
    check("cv_id", sum(cv[r] * comb(a + j, r) for r in range(d + 1)), rh[j])
  return cv


def tr2(mat):
  n = len(mat)
  return [sum((((mat[j] >> i) & 1) << j) for j in range(n)) for i in range(n)]


def mm2(a, b):
  n, bt = len(a), tr2(b)
  return [sum((((a[r] & bt[c]).bit_count() & 1) << c) for c in range(n)) for r in range(n)]


def inv2(mat):
  n = len(mat)
  aug = [[(mat[r] >> c) & 1 for c in range(n)] + [1 if r == c else 0 for c in range(n)] for r in range(n)]
  for c in range(n):
    pv = next(r for r in range(c, n) if aug[r][c])
    aug[c], aug[pv] = aug[pv], aug[c]
    for r in range(n):
      if r != c and aug[r][c]:
        aug[r] = [x ^ y for x, y in zip(aug[r], aug[c], strict=True)]
  return [sum(aug[r][n + c] << c for c in range(n)) for r in range(n)]


def kblock_thm11():
  t6 = [3, 6, 12, 24, 48, 37]
  t6i = inv2(t6)
  t6t, t6it = tr2(t6), tr2(t6i)
  check("t6_inv", mm2(t6, t6i), [1 << i for i in range(6)])
  blk_basis, off_bad = [], 0
  for r in range(3):
    a, b = 2 * r, 2 * r + 1
    m = [0] * 6
    m[a], m[b] = 1 << b, 1 << a
    mt = mm2(t6t, mm2(m, t6))
    rec = mm2(t6it, mm2(mt, t6i))
    off_bad += sum((rec[i] >> j) & 1 for i in range(6) for j in range(6) if (i // 2) != (j // 2))
    blk_basis.append([(mt[i] >> j) & 1 for i in range(6) for j in range(i + 1, 6)])
  dim_blk = rk_mod(blk_basis, 2)
  g4 = (
    lambda u: 1 if u == 3 else 0,
    lambda u: 1 if u == 3 else 0,
    lambda u: (u & 1) ^ ((u >> 1) & 1),
    lambda u: 1 if u != 0 else 0,
  )
  cv = cv_coeffs(0, 2)
  errs, miss = 0, 0
  for x in range(256):
    n = sum(g4[r]((x >> (2 * r)) & 3) for r in range(4))
    if n > 2:
      miss += 1
    ap = (sum(cv[d] * comb(n, d) for d in range(3)) % 3 + 3) % 3
    if ap != (2 if (n & 1) else 1):
      errs += 1
  rk_ub = sum(comb(4, d) * (3 ** d) for d in range(3))
  def max_blk_corr(cross_edges):
    best = Q(0)
    for g1 in range(16):
      for g2 in range(16):
        s = 0
        for x in range(16):
          u, v = x & 3, (x >> 2) & 3
          q = sum(((u >> i) & 1) * ((v >> j) & 1) for i, j in cross_edges) & 1
          s += -1 if (q ^ ((g1 >> u) & 1) ^ ((g2 >> v) & 1)) else 1
        c = abs(Q(s, 16))
        if c > best:
          best = c
    return best
  c_rk2 = max_blk_corr(((0, 0), (1, 1)))
  c_rk1 = max_blk_corr(((0, 0), (0, 1), (1, 0), (1, 1)))
  ab_mats = [(((a & 1) * (b & 1)) | (((a & 1) * ((b >> 1) & 1)) << 1) | ((((a >> 1) & 1) * (b & 1)) << 2) | ((((a >> 1) & 1) * ((b >> 1) & 1)) << 3)) for a in range(4) for b in range(4)]
  ab_span = rk_mod([[(m >> j) & 1 for j in range(4)] for m in ab_mats], 2)
  ab_maxrk = max(rk_mod([[(m & 1), (m >> 1) & 1], [(m >> 2) & 1, (m >> 3) & 1]], 2) for m in ab_mats)
  ab_min_bias = min(Q(sum(1 for m in ab_mats if (m & u).bit_count() & 1), 16) for u in range(1, 16))
  return (dim_blk, off_bad, Q(miss, 256), Q(errs, 256), rk_ub, c_rk2, c_rk1, ab_span, ab_maxrk, ab_min_bias)


def fver_4corner():
  h, vd, pl = 4, 10, 1033
  nv = [nu2(x, h) for x in range(16)]
  p_idx, idx = {}, h
  for i in range(h):
    for j in range(i + 1, h):
      p_idx[(i, j)] = idx
      idx += 1
  t4 = [3, 6, 12, 11]
  t4i = inv2(t4)
  t4it = tr2(t4i)
  check("t4_inv", mm2(t4, t4i), [1, 2, 4, 8])
  min_span, min_avgw, min_frac_w, min_frac_nz = 6, Q(100), Q(1), Q(1)
  for z in range(1, 16):
    alts, wts, nzs = [], [], 0
    for y in range(16):
      w = gmul(nv[y], nv[z], vd, pl)
      am, vec = [0] * 4, []
      for i in range(4):
        for j in range(i + 1, 4):
          bit = gtr(gmul(1 << p_idx[(i, j)], w, vd, pl), vd, pl)
          vec.append(bit)
          if bit:
            am[i] |= 1 << j
            am[j] |= 1 << i
      alts.append(vec)
      at = mm2(t4it, mm2(am, t4i))
      wt = sum(((at[i] >> j) & 1) for i in (0, 1) for j in (2, 3))
      wts.append(wt)
      if wt > 0:
        nzs += 1
    min_span = min(min_span, rk_mod(alts, 2))
    min_avgw = min(min_avgw, Q(sum(wts), 16))
    min_frac_w = min(min_frac_w, Q(sum(1 for wt in wts if wt * 8 >= 4), 16))
    min_frac_nz = min(min_frac_nz, Q(nzs, 16))
  bm = ((1, 1), (1, 3))
  f1 = lambda u: (100 if u == 0 else 0) + 2 * (u & 1) * ((u >> 1) & 1)
  f2 = lambda v: (-70 if v == 3 else 0) + 4 * (v & 1)
  ntil = lambda u, v: f1(u) + f2(v) + sum(bm[i][j] * ((u >> i) & 1) * ((v >> j) & 1) for i in (0, 1) for j in (0, 1))
  par_bad = sum(1 for u in range(4) for v in range(4) if (ntil(u, v) & 1) != (sum(((u >> i) & 1) * ((v >> j) & 1) for i in (0, 1) for j in (0, 1)) & 1))
  d_bad, s1, s2, s4, r1_s2, r1_s4 = 0, 0, 0, 0, 0, 0
  for u0, u1, v0, v1 in product(range(4), repeat=4):
    dl = ntil(u0, v0) - ntil(u0, v1) - ntil(u1, v0) + ntil(u1, v1)
    bl = sum(bm[i][j] * (((u0 >> i) & 1) - ((u1 >> i) & 1)) * (((v0 >> j) & 1) - ((v1 >> j) & 1)) for i in (0, 1) for j in (0, 1))
    if dl != bl:
      d_bad += 1
    s1 += dl
    s2 += dl * dl
    s4 += dl ** 4
    dl1 = sum((((u0 >> i) & 1) - ((u1 >> i) & 1)) for i in (0, 1)) * sum((((v0 >> j) & 1) - ((v1 >> j) & 1)) for j in (0, 1))
    r1_s2 += dl1 * dl1
    r1_s4 += dl1 ** 4
  v_dl = Q(s2, 256)
  kurt = Q(s4, 256) / (v_dl * v_dl)
  k_r1_2 = Q(r1_s4, 256) / (Q(r1_s2, 256) ** 2)
  check("fc_zero", (par_bad, d_bad, s1), (0, 0, 0))
  bm3 = ((3, 3), (3, 3))
  nt3 = [f1(u) + f2(v) + sum(bm3[i][j] * ((u >> i) & 1) * ((v >> j) & 1) for i in (0, 1) for j in (0, 1)) for u in range(4) for v in range(4)]
  miss_sp1 = 1 - max(Q(sum(1 for val in nt3 if a <= val <= a + 1), 16) for a in range(min(nt3), max(nt3) + 1))
  pz_lb1 = Q(1, 36) * (1 - Q(4, 9)) ** 2
  return (min_span, min_avgw, min_frac_w, min_frac_nz, sum(nt3), v_dl, kurt, k_r1_2, miss_sp1, pz_lb1)


def gowers_grm2():
  nv = [nu2(x, 3) for x in range(8)]
  mz = [[2 if gtr(gmul(nv[x], gmul(nv[y], nv[1], 6, 67), 6, 67), 6, 67) else 1 for y in range(8)] for x in range(8)]
  walsh = {tuple((2 if ((x & a).bit_count() & 1) ^ c else 1) for x in range(8)) for a in range(8) for c in (0, 1)}
  s1_nonw = sum(1 for a in range(1, 8) for y in range(8) if tuple((mz[x][y] * mz[x ^ a][y]) % 3 for x in range(8)) not in walsh)
  s2_rk1 = sum(
    1
    for a1 in range(1, 8)
    for a2 in range(1, 8)
    if rk_mod([[(mz[x][y] * mz[x ^ a1][y] * mz[x ^ a2][y] * mz[x ^ a1 ^ a2][y]) % 3 for y in range(8)] for x in range(8)], 3) == 1
  )
  u3_one = sum(
    1
    for a1, a2, a3 in product(range(1, 8), repeat=3)
    if all(
      (mz[x][y] * mz[x ^ a1][y] * mz[x ^ a2][y] * mz[x ^ a3][y]
       * mz[x ^ a1 ^ a2][y] * mz[x ^ a1 ^ a3][y] * mz[x ^ a2 ^ a3][y] * mz[x ^ a1 ^ a2 ^ a3][y]) % 3 == 1
      for x in range(8)
      for y in range(8)
    )
  )
  grm = [[2 if ((nv[x] & w).bit_count() & 1) else 1 for w in range(64)] for x in range(8)]
  h3 = [[2 if ((x & y).bit_count() & 1) else 1 for y in range(8)] for x in range(8)]
  ex_ok = sum(1 for w0 in range(64) for x in range(8) for y in range(8) if (grm[x][w0 ^ y] * grm[x][w0]) % 3 == h3[x][y])
  u_mat = [[1, (x & 1), ((x >> 1) & 1), ((x >> 2) & 1)] for x in range(8)]
  ap_mat = [[(u_mat[x][0] * grm[0][w] + u_mat[x][1] * (grm[1][w] - grm[0][w]) + u_mat[x][2] * (grm[2][w] - grm[0][w]) + u_mat[x][3] * (grm[4][w] - grm[0][w])) % 3 for w in range(64)] for x in range(8)]
  check("ap_rk4", rk_mod(ap_mat, 3), 4)
  g_err = Q(sum(1 for x in range(8) for w in range(64) if ap_mat[x][w] != grm[x][w]), 512)
  sh_errs = [Q(sum(1 for x in range(8) for y in range(8) if (ap_mat[x][w0 ^ y] * grm[x][w0]) % 3 != h3[x][y]), 64) for w0 in range(64)]
  check("sh_mean", sum(sh_errs) / 64, g_err)
  return (s1_nonw, s2_rk1, u3_one, ex_ok, g_err, min(sh_errs), (1 << 16) - (256 + comb(256, 2)), (10 + comb(10, 2)) - 10 * 5)


def smooth_menu_thm21():
  exp_mem = lambda al, gm: Q(2, 4 + al + 2 * gm)
  lm = tuple(exp_mem(al, Q(0)) for al in (Q(0), Q(1, 4), Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4), Q(1)))
  gain_half = lm[3] - lm[6]
  poly_half = exp_mem(Q(1, 2), Q(1, 10)) - Q(2, 5)
  surf = lambda al, th: Q(1, 2 + min(al / 2, max(Q(0), al - th)))
  s_vals = tuple(surf(al, th) for al, th in ((Q(1, 2), Q(0)), (Q(1, 2), Q(1, 4)), (Q(1, 2), Q(3, 8)), (Q(1, 2), Q(1, 2)), (Q(1), Q(1, 2)), (Q(1), Q(3, 4)), (Q(1), Q(1))))
  a1, b1 = 1, 0
  for _ in range(11):
    a1, b1 = a1 + 3 * b1, a1 + b1
  m_sq = (65536 - a1) ** 2 - 3 * b1 * b1
  a2, b2 = 1, 0
  for _ in range(3):
    a2, b2 = 3 * a2 + 10 * b2, a2 + 3 * b2
  m_al = (256 - a2) ** 2 - 10 * b2 * b2
  mg_half = (Q(44, 107) - Q(2, 5), Q(12, 29) - Q(2, 5), Q(36, 89) - Q(2, 5))
  sq_pk = max(10 * k - 50 + k - k * k for k in range(10, 41))
  def e_alt(u, k):
    return Q(k * u, 2) + Q(k * k, 12) - Q(u * u, 4) if k <= 3 * u else Q(u * k - u * u, 1)
  alt_pk1 = max(e_alt(30, k) + Q(k, 1) - Q(k * (k - 1), 2) for k in range(30, 91))
  alt_pk2 = max(e_alt(30, k) + Q(k, 1) - Q(k * (k - 1), 2) for k in range(91, 121))
  return (lm, gain_half, poly_half, s_vals, m_sq, m_al, mg_half, sq_pk, alt_pk1, alt_pk2)


def tightness_prop22():
  sq_cnt = [0, 0, 0, 0]
  for r0, r1, r2 in product(range(8), repeat=3):
    sq_cnt[3 - rk_mod([[(r >> c) & 1 for c in range(3)] for r in (r0, r1, r2)], 2)] += 1
  qpoch = lambda n: Q(1) if n == 0 else qpoch(n - 1) * (1 - Q(1, 1 << n))
  for u in range(4):
    ex = Q(1, 1 << (u * u)) * (qpoch(3) ** 2) / ((qpoch(u) ** 2) * qpoch(3 - u))
    check("sq_dist", Q(sq_cnt[u], 512), ex)
  alt_cnt = {0: 0, 2: 0, 4: 0}
  pairs4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
  for m in range(64):
    rows = [[0] * 4 for _ in range(4)]
    for bit, (i, j) in enumerate(pairs4):
      if (m >> bit) & 1:
        rows[i][j] = rows[j][i] = 1
    alt_cnt[4 - rk_mod(rows, 2)] += 1
  qpoch2 = lambda r: Q(1) if r == 0 else qpoch2(r - 1) * (1 - Q(1, 1 << (2 * r)))
  for u in (0, 2, 4):
    ex = Q(1, 1 << comb(u, 2)) * qpoch(4) / (qpoch2((4 - u) // 2) * qpoch(u))
    check("alt_dist", Q(alt_cnt[u], 64), ex)
  ep10 = qpoch(10)
  j_ex, u_ex = 1 << 10, 2
  return (tuple(sq_cnt), (alt_cnt[0], alt_cnt[2], alt_cnt[4]), ep10, Q(j_ex, 16 << (u_ex * u_ex)))


def thorp_rank1_thm31():
  def opt_bd(m, d0, g):
    return ((1 - g) ** (m - d0)) * (g ** d0) * Q(m ** m, (d0 ** d0) * ((m - d0) ** (m - d0)))
  def fix_bd(m, d0, g):
    return (Q(4) ** d0) * ((1 - Q(3, 4) * g) ** m)
  sq5_old, sq5_new = fix_bd(5, 1, Q(24, 25)), opt_bd(5, 1, Q(24, 25))
  al2_old, al2_new = fix_bd(4, 1, Q(15, 16)), opt_bd(4, 1, Q(15, 16))
  bg = Q(1695, 4096)
  ba_gap = fix_bd(4, 1, bg) - opt_bd(4, 1, bg)
  s3 = list(permutations(range(3)))
  p_s3 = [Q(7, 12) if pm == (0, 1, 2) else Q(1, 12) for pm in s3]
  check("p_sum", sum(p_s3), Q(1))
  m_op = [[Q(0)] * 3 for _ in range(3)]
  for pm, pr in zip(s3, p_s3, strict=True):
    for j in range(3):
      i = pm[j]
      if i != 0:
        m_op[i][j] += pr
  mtm = [[sum(m_op[k][i] * m_op[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
  ms_lem = sylvester([[(Q(13, 16) if i == j else Q(0)) - mtm[i][j] for j in range(3)] for i in range(3)])
  ms_ex = sylvester([[(Q(3, 4) if i == j else Q(0)) - mtm[i][j] for j in range(3)] for i in range(3)])
  check("sg_pd", (tuple(v > 0 for v in ms_lem), tuple(v > 0 for v in ms_ex[:2]), ms_ex[2]), ((True, True, True), (True, True), Q(0)))
  mpo_1w = max(Q(0) if psi == 0 else Q(1) for psi in range(3))
  steps = [(pm, xi, pr / 2) for pm, pr in zip(s3, p_s3, strict=True) for xi in (0, 1)]
  def apply_step(pm, xi, vec):
    out = [Q(0)] * 3
    for j in range(3):
      i = pm[j]
      out[i] = -vec[j] if (i == 0 and xi == 1) else vec[j]
    return out
  v0, e_all = [Q(1), Q(1), Q(1)], [Q(0)] * 3
  e1_step = [sum(w * apply_step(p, x, v0)[k] for p, x, w in steps) for k in range(3)]
  check("m_match", e1_step, [sum(m_op[k][j] * v0[j] for j in range(3)) for k in range(3)])
  e_x1, e_x2 = [[Q(0)] * 3 for _ in range(12)], [[Q(0)] * 3 for _ in range(12)]
  for i1, (p1, x1, w1) in enumerate(steps):
    for i2, (p2, x2, w2) in enumerate(steps):
      u = apply_step(p1, x1, apply_step(p2, x2, v0))
      for k in range(3):
        e_all[k] += w1 * w2 * u[k]
        e_x1[i1][k] += w2 * u[k]
        e_x2[i2][k] += w1 * u[k]
  en0 = sum(c * c for c in e_all) / 3
  en1_1 = sum(w1 * sum((e_x1[i1][k] - e_all[k]) ** 2 for k in range(3)) for i1, (_, _, w1) in enumerate(steps)) / 3
  en1_2 = sum(w2 * sum((e_x2[i2][k] - e_all[k]) ** 2 for k in range(3)) for i2, (_, _, w2) in enumerate(steps)) / 3
  e_le1 = en0 + en1_1 + en1_2
  th5_old, th5_new = fix_bd(5, 1, Q(1, 4)), opt_bd(5, 1, Q(1, 4))
  m0 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
  k_inv = sum(1 for pm in s3 if 3 - rk_mod([m0[pm[i]] for i in range(3)], 2) == 1)
  return (sq5_old, sq5_new, al2_old, al2_new, ba_gap, ms_lem[-1], ms_ex[-1], mpo_1w, en0, e_le1, th5_old, th5_new, k_inv)


def compute():
  return {
    "kb": kblock_thm11(),
    "fc": fver_4corner(),
    "gw": gowers_grm2(),
    "sm": smooth_menu_thm21(),
    "tg": tightness_prop22(),
    "th": thorp_rank1_thm31(),
  }


EXPECTED = {
  "kb": (3, 0, Q(25, 128), Q(25, 128), 67, Q(1, 2), Q(1, 2), 4, 1, Q(1, 4)),
  "fc": (6, Q(3, 2), Q(3, 4), Q(3, 4), 208, Q(3, 1), Q(59, 12), Q(25, 4), Q(13, 16), Q(25, 2916)),
  "gw": (0, 49, 343, 4096, Q(41, 128), Q(5, 32), 32640, 5),
  "sm": ((Q(1, 2), Q(8, 17), Q(6, 13), Q(4, 9), Q(3, 7), Q(8, 19), Q(2, 5)), Q(2, 45), Q(6, 235), (Q(4, 9), Q(4, 9), Q(8, 17), Q(1, 2), Q(2, 5), Q(4, 9), Q(1, 2)), 146798592, 5631, (Q(6, 535), Q(2, 145), Q(2, 445)), -40, Q(-105, 1), Q(-2174, 1)),
  "tg": ((168, 294, 49, 1), (28, 35, 1), Q(10414855105976475, 36028797018963968), Q(4, 1)),
  "th": (Q(67228, 9765625), Q(3, 100000), Q(130321, 4194304), Q(5, 2304), Q(18562445534684249, 162129586585337856), Q(117, 4096), Q(0, 1), Q(1, 1), Q(25, 54), Q(37, 54), Q(371293, 262144), Q(253125, 262144), 6),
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
  print("74X | exact checks |", len(tests), "records |", len(muts), "coords")
  print("1 kb", w["kb"][:5], w["kb"][5:])
  print("1 fc", w["fc"][:5], w["fc"][5:])
  print("1 gw", w["gw"][:4], w["gw"][4:])
  print("2 sm", w["sm"][:3], w["sm"][4:7], w["sm"][7:])
  print("2 tg", w["tg"])
  print("3 th", w["th"][:4], w["th"][5:10], w["th"][10:])


if __name__ == "__main__":
  main()
