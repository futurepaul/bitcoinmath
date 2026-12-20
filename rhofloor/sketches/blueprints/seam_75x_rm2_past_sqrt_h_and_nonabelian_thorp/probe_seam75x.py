"""Seam 75X exact rational checks."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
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


def inv_mod3(mat):
  n = len(mat)
  aug = [[mat[r][c] % 3 for c in range(n)] + [1 if r == c else 0 for c in range(n)] for r in range(n)]
  for c in range(n):
    pv = next((r for r in range(c, n) if aug[r][c]), None)
    if pv is None:
      return None
    aug[c], aug[pv] = aug[pv], aug[c]
    iv = pow(aug[c][c], -1, 3)
    aug[c] = [(x * iv) % 3 for x in aug[c]]
    for r in range(n):
      if r != c and aug[r][c]:
        f = aug[r][c]
        aug[r] = [(x - f * y) % 3 for x, y in zip(aug[r], aug[c], strict=True)]
  return [row[n:] for row in aug]


def perm_mod3(mat):
  n, tot = len(mat), 0
  for mask in range(1, 1 << n):
    bits, prod = mask.bit_count(), 1
    for i in range(n):
      s = sum(mat[i][j] for j in range(n) if (mask >> j) & 1) % 3
      prod = (prod * s) % 3
      if prod == 0:
        break
    tot = (tot - prod) % 3 if ((n - bits) & 1) else (tot + prod) % 3
  return tot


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
  out, idx = x, h
  for i in range(h):
    for j in range(i + 1, h):
      if ((x >> i) & 1) and ((x >> j) & 1):
        out |= 1 << idx
      idx += 1
  return out


def tr_vec(u, h, pl):
  return sum((gtr(gmul(1 << i, u, h, pl), h, pl) << i) for i in range(h))


def wedge_alt(v1, v2, h):
  am, vec = [0] * h, []
  for i in range(h):
    for j in range(i + 1, h):
      bit = (((v1 >> i) & 1) & ((v2 >> j) & 1)) ^ (((v2 >> i) & 1) & ((v1 >> j) & 1))
      vec.append(bit)
      if bit:
        am[i] |= 1 << j
        am[j] |= 1 << i
  return am, vec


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


def fver_slice(h, vd, pl, z):
  nv = [nu2(x, h) for x in range(1 << h)]
  return [[2 if gtr(gmul(nv[x], gmul(nv[y], nv[z], vd, pl), vd, pl), vd, pl) else 1 for y in range(1 << h)] for x in range(1 << h)]


def walsh_dickson_thm11():
  h, pl = 4, 19
  min_span, max_altrk, min_avgw, min_frac_w = 6, 0, Q(100), Q(1)
  for z in range(1, 16):
    alts, wts = [], []
    for y in range(16):
      u = gmul(y, z, h, pl)
      am, vec = wedge_alt(tr_vec(u, h, pl), tr_vec(gmul(u, u, h, pl), h, pl), h)
      alts.append(vec)
      max_altrk = max(max_altrk, rk2(am))
      wts.append(sum(((am[i] >> j) & 1) for i in (0, 1) for j in (2, 3)))
    min_span = min(min_span, rk_mod(alts, 2))
    min_avgw = min(min_avgw, Q(sum(wts), 16))
    min_frac_w = min(min_frac_w, Q(sum(1 for wt in wts if wt * 8 >= 4), 16))
  wd_bad = 0
  for u in range(16):
    v1, v2 = tr_vec(u, h, pl), tr_vec(gmul(u, u, h, pl), h, pl)
    for x in range(16):
      lhs = 2 if (((x & v1).bit_count() & 1) & ((x & v2).bit_count() & 1)) else 1
      h1, h2 = (2 if ((x & v1).bit_count() & 1) else 1), (2 if ((x & v2).bit_count() & 1) else 1)
      h12 = 2 if ((x & (v1 ^ v2)).bit_count() & 1) else 1
      if lhs != (-1 - h1 - h2 + h12) % 3:
        wd_bad += 1
  h4_ap = [[0] * 16 for _ in range(16)]
  for u in range(16):
    w = u.bit_count()
    cv = cv_solve(max(0, (w // 2) - 1) if w > 2 else 0, 2, lambda n: -1 if (n & 1) else 1)
    for x in range(16):
      n = (x & u).bit_count()
      h4_ap[x][u] = sum(cv[d] * comb(n, d) for d in range(3)) % 3
  fr_tr, fr_ap, errs = [[0] * 16 for _ in range(16)], [[0] * 16 for _ in range(16)], 0
  for y in range(16):
    v1, v2 = tr_vec(y, h, pl), tr_vec(gmul(y, y, h, pl), h, pl)
    for x in range(16):
      fr_tr[x][y] = 2 if (((x & v1).bit_count() & 1) & ((x & v2).bit_count() & 1)) else 1
      fr_ap[x][y] = (-1 - h4_ap[x][v1] - h4_ap[x][v2] + h4_ap[x][v1 ^ v2]) % 3
      if fr_ap[x][y] != fr_tr[x][y]:
        errs += 1
  alts5, max_rk5 = [], 0
  for y in range(32):
    am, vec = wedge_alt(tr_vec(y, 5, 37), tr_vec(gmul(y, y, 5, 37), 5, 37), 5)
    alts5.append(vec)
    max_rk5 = max(max_rk5, rk2(am))
  return (min_span, max_altrk, min_avgw, min_frac_w, wd_bad, rk_mod(h4_ap, 3), rk_mod(fr_tr, 3), rk_mod(fr_ap, 3), Q(errs, 256), rk_mod(alts5, 2), max_rk5)


def selfdual_albert_thm11():
  h, vd, pl = 4, 10, 1033
  basis, sub = [], [1 << i for i in range(vd)]
  for step in range(vd):
    rem = vd - step
    cands = list(sub) + [sub[i] ^ sub[j] for i in range(len(sub)) for j in range(i + 1, len(sub))]
    for v in cands:
      if gtr(v, vd, pl) != 1:
        continue
      ts = [gtr(gmul(v, s, vd, pl), vd, pl) for s in sub]
      piv = ts.index(1)
      new_sub = [s ^ sub[piv] if ts[i] else s for i, s in enumerate(sub) if i != piv]
      if rem == 1 or any(gtr(w, vd, pl) == 1 for w in new_sub):
        basis.append(v)
        sub = new_sub
        break
  sd_ok = sum(1 for i in range(vd) for j in range(vd) if gtr(gmul(basis[i], basis[j], vd, pl), vd, pl) == (1 if i == j else 0))
  xor_all = 0
  for b in basis:
    xor_all ^= b
  check("sd_id", (sd_ok, xor_all), (100, 1))
  phi = [0] * 16
  for x in range(16):
    u, val = nu2(x, h), 0
    for r in range(vd):
      if (u >> r) & 1:
        val ^= basis[r]
    phi[x] = val
  check("phi_all1", phi[15], 1)
  id_match = sum(1 for x in range(16) for y in range(16) if gtr(gmul(phi[x], gmul(phi[y], phi[15], vd, pl), vd, pl), vd, pl) == ((((x & y).bit_count() * ((x & y).bit_count() + 1)) // 2) & 1))
  p_idx = {(i, j): h + idx for idx, (i, j) in enumerate(combinations(range(h), 2))}
  chain_bad = 0
  def scan_z(z):
    nonlocal chain_bad
    alts, h_alt, h_off = [], [0, 0, 0], [0, 0, 0, 0, 0]
    for y in range(16):
      w, am, vec = gmul(phi[y], phi[z], vd, pl), [0] * 4, []
      for i in range(4):
        for j in range(i + 1, 4):
          bit = gtr(gmul(basis[p_idx[(i, j)]], w, vd, pl), vd, pl)
          vec.append(bit)
          if bit:
            am[i] |= 1 << j
            am[j] |= 1 << i
      alts.append(vec)
      ra, ro, rc = rk2(am), rk_off(am, 4), rk2([am[i] >> 2 for i in (0, 1)])
      if not (rc <= ro <= ra):
        chain_bad += 1
      h_alt[ra // 2] += 1
      h_off[ro] += 1
    return rk_mod(alts, 2), tuple(h_alt), tuple(h_off)
  sp15, ha15, ho15 = scan_z(15)
  sp1, _, ho1 = scan_z(1)
  m14_tr = [[2 if ((((x & y).bit_count() * ((x & y).bit_count() + 1)) // 2) & 1) else 1 for y in range(16)] for x in range(16)]
  m14_ap, err14 = [[0] * 16 for _ in range(16)], 0
  for y in range(16):
    w = y.bit_count()
    cv = cv_solve(max(0, (w // 2) - 1) if w > 2 else 0, 2, lambda n: -1 if (((n * (n + 1)) // 2) & 1) else 1)
    for x in range(16):
      n = (x & y).bit_count()
      m14_ap[x][y] = sum(cv[d] * comb(n, d) for d in range(3)) % 3
      if m14_ap[x][y] != m14_tr[x][y]:
        err14 += 1
  return (id_match, sp15, ha15, ho15[:2], sp1, ho1[:4], rk_mod(m14_tr, 3), rk_mod(m14_ap, 3), Q(err14, 256), chain_bad, comb(16, 2) - 72)


def bns_deriv_thm12():
  pl3 = 11
  cubes = [gmul(x, gmul(x, x, 3, pl3), 3, pl3) for x in range(8)]
  tot_g = sum(abs(sum(-1 if gtr(gmul(gmul(cubes[x0] ^ cubes[x1], cubes[y0] ^ cubes[y1], 3, pl3), cubes[z], 3, pl3), 3, pl3) else 1 for z in range(8))) for x0, x1, y0, y1 in product(range(8), repeat=4))
  bns4_g = Q(tot_g, 8 ** 5)
  check("gold_bns4", bns4_g, Q(15, 64))
  gold_minrk = 3
  for c in range(1, 8):
    am = [0] * 3
    for i, j in combinations(range(3), 2):
      ei, ej = 1 << i, 1 << j
      if gtr(gmul(c, gmul(gmul(ei, ei, 3, pl3), ej, 3, pl3) ^ gmul(ei, gmul(ej, ej, 3, pl3), 3, pl3), 3, pl3), 3, pl3):
        am[i] |= 1 << j
        am[j] |= 1 << i
    gold_minrk = min(gold_minrk, rk2(am))
  pl6, nv3, diffs = 67, [nu2(x, 3) for x in range(8)], {}
  for x0, x1 in product(range(8), repeat=2):
    d = nv3[x0] ^ nv3[x1]
    diffs[d] = diffs.get(d, 0) + 1
  cache, t_abs, t_sq = {}, 0, 0
  for u, cu in diffs.items():
    for v, cv in diffs.items():
      w = gmul(u, v, 6, pl6)
      if w not in cache:
        cache[w] = abs(sum(-1 if gtr(gmul(w, nv3[z], 6, pl6), 6, pl6) else 1 for z in range(8)))
      val, wt = cache[w], cu * cv
      t_abs += wt * val
      t_sq += wt * val * val
  fv3 = [[[gtr(gmul(nv3[x], gmul(nv3[y], nv3[z], 6, pl6), 6, pl6), 6, pl6) for z in range(8)] for y in range(8)] for x in range(8)]
  bad_111 = 0
  for a, b, c in ((1, 1, 1), (3, 5, 7), (7, 6, 4)):
    d111 = [[[fv3[x][y][z] ^ fv3[x ^ a][y][z] ^ fv3[x][y ^ b][z] ^ fv3[x][y][z ^ c] ^ fv3[x ^ a][y ^ b][z] ^ fv3[x ^ a][y][z ^ c] ^ fv3[x][y ^ b][z ^ c] ^ fv3[x ^ a][y ^ b][z ^ c] for z in range(8)] for y in range(8)] for x in range(8)]
    for x, y, z in product(range(8), repeat=3):
      for u, v in ((1, 2), (1, 4), (2, 4)):
        bad_111 += (d111[x][y][z] ^ d111[x ^ u][y][z] ^ d111[x ^ v][y][z] ^ d111[x ^ u ^ v][y][z]) + (d111[x][y][z] ^ d111[x][y ^ u][z] ^ d111[x][y ^ v][z] ^ d111[x][y ^ u ^ v][z]) + (d111[x][y][z] ^ d111[x][y][z ^ u] ^ d111[x][y][z ^ v] ^ d111[x][y][z ^ u ^ v])
  bad_211 = sum(1 for a1, a2, b, c in ((1, 2, 3, 5), (3, 5, 7, 1)) for y in range(8) for z in range(8) if len({sum(fv3[x ^ (e1 * a1) ^ (e2 * a2)][y ^ (eb * b)][z ^ (ec * c)] for e1, e2, eb, ec in product((0, 1), repeat=4)) & 1 for x in range(8)}) != 1)
  f333 = lambda x, y, z: 1 if (x == 7 and y == 7 and z == 7) else 0
  d333 = lambda x, y, z: f333(x ^ 1, y, z) ^ f333(x, y, z)
  s2_xyz = (d333(0, 7, 7) ^ d333(2, 7, 7) ^ d333(4, 7, 7) ^ d333(6, 7, 7), d333(6, 4, 7) ^ d333(6, 5, 7) ^ d333(6, 6, 7) ^ d333(6, 7, 7), d333(6, 7, 4) ^ d333(6, 7, 5) ^ d333(6, 7, 6) ^ d333(6, 7, 7))
  check("u3_const", {sum(f333(x ^ e1 ^ (e2 << 1) ^ (e3 << 2), 7, 7) for e1, e2, e3 in product((0, 1), repeat=3)) & 1 for x in range(8)}, {1})
  return (len(set(cubes)), bns4_g, gold_minrk, len(diffs), Q(t_abs, 8 ** 5), Q(t_sq, 8 ** 6), bad_111, bad_211, s2_xyz, (1 << 4) - (3 ** 2))


def delta_surface_thm21():
  def all_subs(n):
    out, seen = {k: [] for k in range(n + 1)}, set()
    out[0].append(((), frozenset([0])))
    for k in range(1, n + 1):
      for bas, sp in out[k - 1]:
        for v in range(1, 1 << n):
          if v not in sp:
            nsp = frozenset(sp | {v ^ u for u in sp})
            if nsp not in seen:
              seen.add(nsp)
              out[k].append((bas + (v,), nsp))
    return out
  mv = lambda m, x: sum((1 << r) for r, rw in enumerate(m) if (rw & x).bit_count() & 1)
  tr = lambda m, rows, cols: [sum((((m[r] >> c) & 1) << r) for r in range(rows)) for c in range(cols)]
  s3, s2, t_ok, f_zero, f_pow = all_subs(3), all_subs(2), 0, 0, 0
  for mat, k0 in (([0, 0, 0, 3], 2), ([2, 1, 0, 1], 1)):
    ka = frozenset(x for x in range(8) if mv(mat, x) == 0)
    kat = [z for z in range(16) if mv(tr(mat, 4, 3), z) == 0]
    for uc in ((1, 8), (1, 2), (4, 8)):
      um = [(((uc[0] >> r) & 1) | (((uc[1] >> r) & 1) << 1)) for r in range(4)]
      for s in range(k0 + 1):
        for _, sp_s in s3[s]:
          if not sp_s.issubset(ka):
            continue
          cv = [0]
          for v in range(1, 8):
            if all((v ^ u) not in sp_s for u in cv):
              cv = cv + [v ^ u for u in cv]
          tot = Q(0)
          for a1 in range(3):
            b1 = 2 - a1
            if b1 > s + 1:
              continue
            for by, spy in s2[a1]:
              wb, cur = [], set(spy)
              for v in range(1, 4):
                if v not in cur:
                  wb.append(v)
                  cur |= {v ^ u for u in list(cur)}
              pr = 1
              for yi in by:
                uy = mv(um, yi)
                pr *= sum(1 for x in cv if (mv(mat, x) ^ uy) == 0)
              uw, ad = [mv(um, wr) for wr in wb], 1
              for r in range(b1):
                ad *= sum(1 for z in kat if all(((z & uw[rp]).bit_count() & 1) == (1 if r == rp else 0) for rp in range(b1)))
              tot += Q(pr * ad, 1 << (b1 * (s + 1 - b1)))
          if s == k0:
            check("lift_one", tot, Q(1))
            t_ok += 1
          elif tot == 0:
            f_zero += 1
          else:
            check("lift_pow", tot, Q(1 << (2 * (k0 - s))))
            f_pow += 1
  qpoch = lambda n: Q(1) if n == 0 else qpoch(n - 1) * (1 - Q(1, 1 << n))
  qpoch2 = lambda r: Q(1) if r == 0 else qpoch2(r - 1) * (1 - Q(1, 1 << (2 * r)))
  def pr_alt(d, k1):
    m = d - k1
    return Q(0) if (m & 1) else Q(1, 1 << comb(k1, 2)) * qpoch(d) / (qpoch2(m // 2) * qpoch(k1))
  pr_rect = lambda m, n, u: Q(0) if (n - u < 0 or n - u > m) else Q(1, 1 << (u * (m - n + u))) * qpoch(m) * qpoch(n) / (qpoch(n - u) * qpoch(m - n + u) * qpoch(u))
  def balt_cnt(d, dl):
    a = d + dl
    prs, cnt = list(combinations(range(a), 2)), [0] * (d + 1)
    for msk in range(1 << len(prs)):
      mt = [[0] * d for _ in range(a)]
      for bt, (i, j) in enumerate(prs):
        bit = (msk >> bt) & 1
        if j < d:
          mt[i][j] = bit
        if i < d:
          mt[j][i] = bit
      rk = rk_mod(mt, 2)
      if msk == 0:
        check("zrk", rk, 0)
      cnt[d - rk] += 1
    tot = sum(cnt)
    for u in range(d + 1):
      check("balt_ex", Q(cnt[u], tot), sum(pr_alt(d, k1) * pr_rect(dl, k1, u) for k1 in range(u, d + 1)))
      if u < d:
        check("balt_fl", Q(cnt[u], tot) > Q(1, 8 << (comb(u, 2) + dl * u)), True)
    return tuple(cnt)
  b31, b41 = balt_cnt(3, 1), balt_cnt(4, 1)
  sq32 = [0, 0, 0]
  for r0, r1, r2 in product(range(4), repeat=3):
    sq32[2 - rk_mod([[(r >> c) & 1 for c in range(2)] for r in (r0, r1, r2)], 2)] += 1
  for u in range(3):
    check("sq32_ex", Q(sq32[u], 64), pr_rect(3, 2, u))
  pk_balt = max(Q(20 * k) - Q(200) + Q(3 * k) - Q(k * (k - 1), 2) - Q(10 * k) for k in range(20, 61))
  surf = lambda al, th, gm: Q(1, 2 + gm + min(al / 2, max(Q(0), al - th)))
  al_h = Q(1, 2)
  vals = tuple(surf(al_h, th, gm) for th, gm in ((Q(1, 4), Q(0)), (Q(3, 8), Q(0)), (al_h, Q(0)), (al_h, Q(1, 10)), (al_h, Q(2, 5)), (Q(3, 8), Q(1, 4))))
  gains = (vals[1] - Q(4, 9), vals[2] - Q(4, 9), vals[3] - Q(4, 9), vals[4] - Q(2, 5), vals[5] - Q(2, 5))
  return (t_ok, f_zero, f_pow, b31, b41, tuple(sq32), pk_balt, vals, gains)


def thorp_toeplitz_thm22_23():
  s3 = list(permutations(range(3)))
  p_s3 = [Q(7, 12) if pm == (0, 1, 2) else Q(1, 12) for pm in s3]
  qmat = [[Q(0)] * 3 for _ in range(3)]
  for pm, pr in zip(s3, p_s3, strict=True):
    for j in range(3):
      qmat[pm[j]][j] += pr
  aq_ex = sum(qmat[2][j] ** 2 for j in range(3))
  bd_new, bd_lin = Q(1, 3) + Q(1, 4), 1 - Q(3, 4) * Q(2, 3) / Q(5, 3)
  opt_bd = lambda m, d0, g: ((1 - g) ** (m - d0)) * (g ** d0) * Q(m ** m, (d0 ** d0) * ((m - d0) ** (m - d0)))
  toep = lambda ag, ar: Q(2, 2 + 2 * ag + ar)
  t_full = tuple(toep(Q(1), al) for al in (Q(0), Q(1, 2), Q(1)))
  t_sub = tuple(toep(al, al) for al in (Q(1, 3), Q(1, 2), Q(2, 3), Q(5, 6), Q(1)))
  amgm = (Q(16 * 16, 4) * (4 * 16)) - (16 * (16 ** 2))
  return (aq_ex, bd_new, Q(7, 36) - (bd_new - Q(1, 6)) ** 2, bd_lin - bd_new, opt_bd(4, 1, 1 - bd_lin), opt_bd(4, 1, 1 - bd_new), t_full, t_sub, (t_sub[1] - Q(4, 9), t_sub[1] - Q(1, 2)), amgm)


def stop_74s_thm31():
  sq_rk = lambda m, p: rk_mod([[(v * v) % p for v in rw] for rw in m], p)
  rks3, prs3, b2r3 = [], [], []
  for z in range(1, 8):
    mz = fver_slice(3, 6, 67, z)
    rks3.append(rk_mod(mz, 3))
    prs3.append(perm_mod3(mz))
    bz = inv_mod3(mz)
    b2r3.append(0 if bz is None else sq_rk(bz, 3))
  rks4 = [rk_mod(fver_slice(4, 10, 1033, z), 3) for z in range(1, 16)]
  m13 = [[2 if ((((x & y).bit_count() * ((x & y).bit_count() + 1)) // 2) & 1) else 1 for y in range(8)] for x in range(8)]
  m3 = fver_slice(3, 6, 67, 3)
  triples = list(combinations(range(8), 3))
  p3_rows = [[(m3[a][i] * (m3[b][j] * m3[c][k] + m3[b][k] * m3[c][j]) + m3[a][j] * (m3[b][i] * m3[c][k] + m3[b][k] * m3[c][i]) + m3[a][k] * (m3[b][i] * m3[c][j] + m3[b][j] * m3[c][i])) % 3 for a, b, c in triples] for i, j, k in triples]
  fr2_p0 = 0
  for z in range(1, 8):
    mz = [[2 if (gtr(gmul(x, gmul(y, z, 3, 11), 3, 11), 3, 11) & gtr(gmul(x, gmul(gmul(y, z, 3, 11), gmul(y, z, 3, 11), 3, 11), 3, 11), 3, 11)) else 1 for y in range(8)] for x in range(8)]
    if perm_mod3(mz) == 0:
      fr2_p0 += 1
    if z == 1:
      fr2_b2rk = sq_rk(inv_mod3(mz), 3)
  h3 = [[2 if ((x & y).bit_count() & 1) else 1 for y in range(8)] for x in range(8)]
  h3_fl, h3_zr = [rw[:] for rw in h3], [rw[:] for rw in h3]
  h3_fl[0][0], h3_zr[0][0] = 2, 0
  check("pert_00", (h3_fl[0][0], h3_zr[0][0]), (2, 0))
  fh2_zero = sum(1 for z1, z2 in product((1, 2), repeat=2) if ((z1 + z2) * (z1 - z2)) % 3 == 0)
  return (sum(1 for r in rks3 if r < 8), sum(1 for r in rks4 if r < 16), min(rks4), (rk_mod(m13, 3), perm_mod3(m13)), b2r3[2], prs3[2], 56 - rk_mod(p3_rows, 3), fr2_p0, fr2_b2rk, sq_rk(inv_mod3(h3), 3), perm_mod3(h3), rk_mod(h3_fl, 3), sq_rk(inv_mod3(h3_zr), 3), fh2_zero, sq_rk(m3, 3), sq_rk(((1, 1, 0), (0, 1, 1), (1, 0, 0)), 2))


def compute():
  return {"wd": walsh_dickson_thm11(), "sd": selfdual_albert_thm11(), "bn": bns_deriv_thm12(), "dl": delta_surface_thm21(), "tp": thorp_toeplitz_thm22_23(), "st": stop_74s_thm31()}


EXPECTED = {
  "wd": (6, 2, Q(3, 2), Q(13, 16), 0, 11, 14, 11, Q(11, 128), 10, 2),
  "sd": (256, 6, (5, 10, 1), (5, 11), 6, (2, 4, 8, 2), 12, 11, Q(1, 256), 0, 48),
  "bn": (8, Q(15, 64), 2, 29, Q(423, 1024), Q(663, 2048), 0, 0, (1, 1, 1), 7),
  "dl": (6, 2, 13, (28, 28, 7, 1), (448, 420, 140, 15, 1), (42, 21, 1), Q(-130, 1), (Q(4, 9), Q(8, 17), Q(1, 2), Q(10, 21), Q(5, 12), Q(8, 19)), (Q(4, 153), Q(1, 18), Q(2, 63), Q(1, 60), Q(2, 95))),
  "tp": (Q(1, 2), Q(7, 12), Q(1, 48), Q(7, 60), Q(5488, 5625), Q(1715, 2187), (Q(1, 2), Q(4, 9), Q(2, 5)), (Q(2, 3), Q(4, 7), Q(1, 2), Q(4, 9), Q(2, 5)), (Q(8, 63), Q(1, 14)), Q(0, 1)),
  "st": (1, 6, 12, (7, 2), 2, 1, 0, 7, 7, 1, 0, 7, 8, 4, 1, 3),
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
  print("75X | exact checks |", len(tests), "records |", len(muts), "coords")
  print("1 wd", w["wd"][:5], w["wd"][5:])
  print("1 sd", w["sd"][:6], w["sd"][6:])
  print("1 bn", w["bn"][:6], w["bn"][6:])
  print("2 dl", w["dl"][:6], w["dl"][6:])
  print("2 tp", w["tp"][:6], w["tp"][6:])
  print("3 st", w["st"][:9], w["st"][9:])


if __name__ == "__main__":
  main()
