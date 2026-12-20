"""Seam 73X exact rational checks."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb

P3 = ((0, 1), (0, 2), (1, 2))
PI3 = {p: k for k, p in enumerate(P3)}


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


def anf9(vals):
  c = list(vals)
  for bit in range(9):
    step = 1 << bit
    for m in range(512):
      if m & step:
        c[m] ^= c[m ^ step]
  return c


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


def act3(pm, c):
  o = 0
  for k, (i, j) in enumerate(P3):
    if (c >> k) & 1:
      a, b = pm[i], pm[j]
      o |= 1 << PI3[(a, b) if a < b else (b, a)]
  return o


def wed3(u, v):
  o = 0
  for k, (i, j) in enumerate(P3):
    if (((u >> i) & (v >> j)) ^ ((u >> j) & (v >> i))) & 1:
      o |= 1 << k
  return o


def mv2(m, x):
  return sum((((m[i] & x).bit_count() & 1) << i) for i in range(len(m)))


def ker3(m):
  return frozenset(x for x in range(8) if mv2(m, x) == 0)


def subspaces(vs, d):
  res = {0: [frozenset([0])]}
  for s in range(1, d + 1):
    cur = set()
    for sp in res[s - 1]:
      for v in vs:
        if v not in sp:
          cur.add(frozenset(x ^ v for x in sp) | sp)
    res[s] = sorted(cur, key=lambda u: sorted(u))
  return res


def ver_thm11():
  nv = [nu2(x, 3) for x in range(8)]
  sp, rks = [], []
  for z in range(1, 8):
    vc = [gmul(nv[y], nv[z], 6, 67) for y in range(8)]
    sp.append(rk_mod([[(v >> b) & 1 for b in range(6)] for v in vc], 2))
    rks.append(rk_mod([[1 + gtr(gmul(nv[x], vc[y], 6, 67), 6, 67) for y in range(8)] for x in range(8)], 3))
  check("sp_all6", min(sp), 6)
  cols_v = {tuple(1 + gtr(gmul(nv[x], gmul(nv[y], nv[z], 6, 67), 6, 67), 6, 67) for x in range(8)) for y, z in product(range(8), repeat=2)}
  cubes = [gmul(x, gmul(x, x, 3, 11), 3, 11) for x in range(8)]
  check("gold_bij", len(set(cubes)), 8)
  cols_g = {tuple(1 + gtr(gmul(cubes[x], gmul(cubes[y], cubes[z], 3, 11), 3, 11), 3, 11) for x in range(8)) for y, z in product(range(8), repeat=2)}
  pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
  diag_rk = rk_mod([[(((y >> i) & (y >> j) & (z >> i) & (z >> j)) & 1) for i, j in pairs4] for y, z in product(range(16), repeat=2)], 2)
  sym_bad = sum(
    1
    for y, z in product(range(16), repeat=2)
    for x in range(16)
    if (sum(((x >> i) & (x >> j) & ((y & z) >> i) & ((y & z) >> j) & 1) for i, j in pairs4) & 1) != (comb((x & y & z).bit_count(), 2) & 1)
  )
  edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
  raw = [sum(((x >> i) & (x >> j) & 1) for i, j in edges) for x in range(16)]
  m0 = Q(sum(raw), 16)
  v0 = Q(sum((v - m0) ** 2 for v in raw), 16)
  degs = [sum(1 for i, j in edges if k in (i, j)) for k in range(4)]
  check("var_raw_id", v0, Q(3 * len(edges), 16) + Q(sum(comb(d, 2) for d in degs), 8))
  bv, bvs = None, None
  for cl in product((0, 2), repeat=4):
    vs = [raw[x] - sum(cl[i] * ((x >> i) & 1) for i in range(4)) for x in range(16)]
    mn = Q(sum(vs), 16)
    vr = Q(sum((v - mn) ** 2 for v in vs), 16)
    if bv is None or vr < bv:
      bv, bvs = vr, vs
  bm = Q(sum(bvs), 16)
  kurt = Q(sum((v - bm) ** 4 for v in bvs), 16) / (bv * bv)
  check("parseval_ge", bv >= Q(len(edges), 16), True)
  check("bb_le", kurt <= 81, True)
  miss1 = 1 - max(Q(sum(1 for v in bvs if a <= v <= a + 1), 16) for a in range(min(bvs), max(bvs) + 1))
  pz1 = Q(1, 81) * (1 - Q(1, 4 * bv)) ** 2
  check("pz_ge", miss1 >= pz1, True)
  return (min(sp), rks.count(8), rks.count(7), len(cols_v), len(cols_g), diag_rk, sym_bad, v0, bv, Q(len(edges), 16), kurt, miss1, pz1, 512 - 324)


def gold_amp():
  nv = [nu2(x, 3) for x in range(8)]
  fv = [gtr(gmul(nv[(m >> 6) & 7], gmul(nv[(m >> 3) & 7], nv[m & 7], 6, 67), 6, 67), 6, 67) for m in range(512)]
  fa = anf9(fv)
  n222 = sum(1 for m, c in enumerate(fa) if c and ((m >> 6) & 7).bit_count() == 2 and ((m >> 3) & 7).bit_count() == 2 and (m & 7).bit_count() == 2)
  bad_sh = sum(
    1
    for sh in range(512)
    if any(c and min(((m >> 6) & 7).bit_count(), ((m >> 3) & 7).bit_count(), (m & 7).bit_count()) >= 2 for m, c in enumerate(anf9([fv[m ^ sh] ^ fv[m] for m in range(512)])))
  )
  dv = [fv[m ^ 511] ^ fv[m] for m in range(512)]
  mx, my, mz = [], [], []
  for m, c in enumerate(anf9(dv)):
    if not c:
      continue
    if ((m >> 6) & 7).bit_count() <= 1:
      mx.append(m)
    elif ((m >> 3) & 7).bit_count() <= 1:
      my.append(m)
    else:
      mz.append(m)
  ev = lambda ms: [sum(1 for mon in ms if (m & mon) == mon) & 1 for m in range(512)]
  gx, gy, gz = ev(mx), ev(my), ev(mz)
  check("sh_sum", all((gx[m] ^ gy[m] ^ gz[m]) == dv[m] for m in range(512)), True)
  cv_out, cv_err = [], []
  for ax, gv in enumerate((gx, gy, gz)):
    ap, er = [0] * 512, 0
    for ot in range(64):
      mk = (lambda u, o=ot: (u << 6) | o) if ax == 0 else ((lambda u, o=ot: ((o >> 3) << 6) | (u << 3) | (o & 7)) if ax == 1 else (lambda u, o=ot: (o << 3) | u))
      p0 = gv[mk(0)]
      bs = [gv[mk(1 << i)] ^ p0 for i in range(3)]
      w = sum(bs)
      cv = cv_coeffs(max(0, (w // 2) - 1) if w > 2 else 0, 2)
      for u in range(8):
        idx = mk(u)
        n = sum(((u >> i) & 1) * bs[i] for i in range(3))
        val = sum(cv[r] * comb(n, r) for r in range(3))
        val = ((-val if p0 else val) % 3 + 3) % 3
        ap[idx] = val
        if val != (2 if gv[idx] else 1):
          er += 1
    cv_out.append(ap)
    cv_err.append(Q(er, 512))
  perr = Q(sum(1 for m in range(512) if (cv_out[0][m] * cv_out[1][m] * cv_out[2][m]) % 3 != (2 if dv[m] else 1)), 512)
  check("prod_ub", perr <= sum(cv_err), True)
  mr = [0, 0, 0]
  for z, a, b in product(range(1, 8), repeat=3):
    fxy = lambda x, y: (gtr(gmul(nv[x], gmul(nv[y], nv[z], 6, 67), 6, 67), 6, 67)
                        ^ gtr(gmul(nv[x ^ a], gmul(nv[y], nv[z], 6, 67), 6, 67), 6, 67)
                        ^ gtr(gmul(nv[x], gmul(nv[y ^ b], nv[z], 6, 67), 6, 67), 6, 67)
                        ^ gtr(gmul(nv[x ^ a], gmul(nv[y ^ b], nv[z], 6, 67), 6, 67), 6, 67))
    mr[rk_mod([[fxy(1 << i, 1 << j) ^ fxy(1 << i, 0) ^ fxy(0, 1 << j) ^ fxy(0, 0) for j in range(3)] for i in range(3)], 2)] += 1
  def albert_max(hh):
    r1 = {nu2(x, hh) for x in range(1, 1 << hh)}
    ds, fr, kk = {0: 0}, {0}, 0
    while len(ds) < (1 << (hh + comb(hh, 2))):
      kk += 1
      nf = {u ^ r for u in fr for r in r1 if (u ^ r) not in ds}
      for v in nf:
        ds[v] = kk
      fr = nf
    return kk, tuple(sum(1 for v in ds.values() if v == j) for j in range(kk + 1))
  a2, h2 = albert_max(2)
  a3, h3 = albert_max(3)
  rm_min = min(sum(((nv[x] & v).bit_count() & 1) ^ c0 for x in range(8)) for v in range(64) for c0 in (0, 1) if v or c0)
  return (n222, bad_sh, len(mx), len(my), len(mz), tuple(cv_err), perr, tuple(mr), a2, h2, a3, h3, Q(rm_min, 8), Q(1, 205) - Q(1, 409))


def mpo_port():
  s3 = list(permutations(range(3)))
  def invp(pm):
    q = [0] * len(pm)
    for i, v in enumerate(pm):
      q[v] = i
    return tuple(q)
  orbs, seen = [], set()
  for c in range(1, 8):
    if c not in seen:
      ob = sorted({act3(pm, c) for pm in s3})
      orbs.append(ob)
      seen.update(ob)
  o1 = orbs[0]
  off_alt = sum(1 for L in s3 for ch in o1 for ps in o1 if ch == act3(L, ps) and act3(invp(L), ch) != ps)
  s2 = [(0, 1), (1, 0)]
  def act_sq(pl, pr, c):
    return sum((1 << (2 * pl[i] + pr[j])) for i in range(2) for j in range(2) if (c >> (2 * i + j)) & 1)
  osq = sorted({act_sq(pl, pr, 1) for pl in s2 for pr in s2})
  off_sq = sum(1 for pl in s2 for pr in s2 for ch in osq for ps in osq if ch == act_sq(pl, pr, ps) and act_sq(pl, (0, 1), ch) != act_sq((0, 1), pr, ps))
  mub = lambda u, a, q: (q ** u.bit_count()) * ((1 - q) ** (a - u.bit_count()))
  def check_cap(psi, qu, qv, cap):
    km = [[sum(mub(v, 3, qv) * (-1 if ((psi & wed3(u ^ u2, v)).bit_count() & 1) else 1) for v in range(8)) for u2 in range(8)] for u in range(8)]
    ms = sylvester([[(cap / mub(u, 3, qu) if u == u2 else Q(0)) - km[u][u2] for u2 in range(8)] for u in range(8)])
    check("psd", all(m >= 0 for m in ms), True)
    return ms[-1]
  d_uu = check_cap(1, Q(1, 2), Q(1, 2), Q(1, 4))
  d_bu1 = check_cap(1, Q(1, 4), Q(1, 2), Q(9, 16))
  d_bu7 = check_cap(7, Q(1, 4), Q(1, 2), Q(9, 16))
  d_bb1 = check_cap(1, Q(1, 4), Q(1, 4), Q(25, 36))
  d_bb7 = check_cap(7, Q(1, 4), Q(1, 4), Q(25, 36))
  check("bb_pd", d_bb1 > 0 and d_bb7 > 0, True)
  ksq = [[sum(mub(v, 2, Q(1, 4)) * (-1 if (((u ^ u2) & 1) & (v & 1)) else 1) for v in range(4)) for u2 in range(4)] for u in range(4)]
  msq = sylvester([[(Q(121, 144) / mub(u, 2, Q(1, 4)) if u == u2 else Q(0)) - ksq[u][u2] for u2 in range(4)] for u in range(4)])
  check("sq_pd", all(m > 0 for m in msq), True)
  return (tuple(len(o) for o in orbs), off_alt, len(osq), off_sq, d_uu, d_bu1, d_bu7, d_bb1, d_bb7, msq[-1], 64 - 63)


def mpo_cond():
  c3 = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
  hits, tot_b = 0, 0
  for u1, u2 in product(range(8), repeat=2):
    if (u1 ^ u2) & 1:
      continue
    for v1, v2 in product(range(8), repeat=2):
      if (v1 ^ v2) & 1:
        continue
      tot_b += 1
      if ((wed3(u1, v1) ^ act3(c3[0], wed3(u2, v2))) & 1) == 0:
        hits += 1
  mu_b, jnt = Q(tot_b, 3 * 64 * 64), Q(hits, 3 * 64 * 64)
  err = abs(jnt - Q(1, 2) * mu_b)
  mpo_sq = mu_b * Q(8, 2) * Q(1, 16)
  check("mpo_le", err * err <= mpo_sq, True)
  check("deg_beat", (16 ** 8) > (2 ** 15) * (4 ** 8), True)
  diag_hit = Q(sum(1 for l1 in c3 for u1, u2 in product(range(8), repeat=2) if ((wed3(u1, u1) ^ act3(l1, wed3(u2, u2))) & 1) == 0), 3 * 64)
  c2 = ((0, 1, 2), (0, 2, 1))
  nf_cols = tuple(len({ps for y in (0, 1) for ps in (1, 2) if 1 == act3(c2[x ^ y], ps)}) for x in (0, 1))
  return (mu_b, jnt, err, mpo_sq, diag_hit, nf_cols)


def sq_lift_mem():
  mt2 = lambda m: [sum((((m[j] >> i) & 1) << j) for j in range(3)) for i in range(3)]
  def rref_piv(sp, d):
    bas = {}
    for v in sorted(sp):
      x = v
      for b in range(d):
        if (x >> b) & 1:
          if b not in bas:
            bas[b] = x
            break
          x ^= bas[b]
    return [bas[b] for b in sorted(bas)], set(bas)
  def comp(sp, d):
    _, pivs = rref_piv(sp, d)
    out = [0]
    for b in range(d):
      if b not in pivs:
        out = out + [x ^ (1 << b) for x in out]
    return out
  uc, vc = (5, 6), (3, 5)
  sy = subspaces(list(range(4)), 2)
  tr_ok, fl_unr, fl_res, fl_zero = 0, 0, 0, 0
  for a in ([1, 2, 4], [1, 2, 3], [3, 0, 0], [0, 0, 0]):
    ka, kat = list(ker3(a)), ker3(mt2(a))
    k0 = len(ka).bit_length() - 1
    ma = [a[i] ^ (vc[0] if ((uc[0] >> i) & 1) else 0) ^ (vc[1] if ((uc[1] >> i) & 1) else 0) for i in range(3)]
    km, sa = ker3(ma), subspaces(ka, 3)
    for s in range(k0 + 1):
      for sp in sa[s]:
        cc, wu, wr, rec = comp(sp, 3), Q(0), Q(0), None
        for a1 in range(3):
          b1 = 2 - a1
          for yadm in sy[a1]:
            yb, wb = rref_piv(yadm, 2)[0], rref_piv(comp(yadm, 2), 2)[0]
            pls = [[x for x in cc if mv2(a, x) == ((uc[0] if (y & 1) else 0) ^ (uc[1] if (y & 2) else 0))] for y in yb]
            uws = [(uc[0] if (w & 1) else 0) ^ (uc[1] if (w & 2) else 0) for w in wb]
            ac = [sum(1 for z in kat if all((((z & uws[rp]).bit_count() & 1) == (1 if r == rp else 0)) for rp in range(b1))) for r in range(b1)]
            np_, na_ = 1, 1
            for xs in pls:
              np_ *= len(xs)
            for c in ac:
              na_ *= c
            if np_ and na_:
              wt = Q(np_ * na_, 1) * (Q(2) ** (-b1 * (s - b1)))
              wu += wt
              if b1 <= s:
                wr += wt
              if s == k0:
                sol = {(v, 0) for v in sp}
                for xi, yi in zip([xs[0] for xs in pls], yb, strict=True):
                  sol |= {(vx ^ xi, vy ^ yi) for vx, vy in sol}
                rec = {vx for vx, vy in sol if ((((vc[0] & vx).bit_count() & 1) | (((vc[1] & vx).bit_count() & 1) << 1)) == vy)}
        if s == k0:
          check("true_w", (wu, wr, rec == km), (Q(1), Q(1), True))
          tr_ok += 1
        else:
          check("false_u", wu, Q(4 ** (k0 - s), 1))
          fl_unr += 1
          if wr == 0:
            fl_zero += 1
          else:
            check("false_r", wr, Q(4 ** (k0 - s), 1))
            fl_res += 1
  a1, b1 = 1, 0
  for _ in range(11):
    a1, b1 = a1 + 3 * b1, a1 + b1
  m_sq = (65536 - a1) ** 2 - 3 * b1 * b1
  a2, b2 = 1, 0
  for _ in range(3):
    a2, b2 = 3 * a2 + 10 * b2, a2 + 3 * b2
  m_al = (256 - a2) ** 2 - 10 * b2 * b2
  check("cont_pos", m_sq > 0 and m_al > 0, True)
  mg = (Q(2, 5) - Q(10, 27), Q(2, 5) - Q(28, 75), Q(2, 5) - Q(42, 115))
  cg = (Q(22, 59) - Q(10, 27), Q(3, 8) - Q(28, 75), Q(18, 49) - Q(42, 115))
  return (tr_ok, fl_unr, fl_res, fl_zero, m_sq, m_al, mg, cg, Q(5, 13) - Q(28, 75))


def qcauchy_cons():
  def qb(n, k):
    if k < 0 or k > n:
      return 0
    nu, de = 1, 1
    for i in range(k):
      nu *= (1 << (n - i)) - 1
      de *= (1 << (i + 1)) - 1
    return nu // de
  def ar(dl, r):
    o = Q((-1) ** r * (1 << (r * (r - 1) // 2)), 1)
    for j in range(r):
      o *= 1 - Q(1, 1 << (dl + j))
    return o
  def qi(dl, n):
    o = Q(1, 1)
    for j in range(n):
      o *= 1 - Q(1 << j, 1 << dl)
    return o
  qc_cnt = 0
  for dl in (1, 2, 3):
    for k in range(5):
      for s in range(k + 1):
        m = k - s
        check("qc_id", sum(qb(m, r) * ar(dl, r) * qi(dl, m - r) for r in range(m + 1)), Q(1 if m == 0 else 0))
        qc_cnt += 1
  all_s = subspaces(list(range(1, 8)), 3)
  emp_cnt = 0
  for mat in ([1, 2, 4], [1, 2, 3], [3, 0, 0], [0, 0, 0]):
    km = ker3(mat)
    for dl in (1, 2):
      h_ker, tot_r = {}, 1 << (3 * dl)
      for rr in product(range(8), repeat=dl):
        kr = ker3(mat + list(rr))
        h_ker[kr] = h_ker.get(kr, 0) + 1
      for s in range(4):
        for sp in all_s[s]:
          est = sum(
            ar(dl, td - s) * (1 << (dl * td)) * Q(sum(c for tk, c in h_ker.items() if len(tk) == (1 << td) and sp.issubset(tk)), tot_r)
            for td in range(s, 4)
          )
          check("emp", est, Q(1 if sp == km else 0))
          emp_cnt += 1
  t1_z = 0
  for dl in (1, 2):
    for h in (2, 3):
      for k in range(h + dl, h + dl + 3):
        for s in range(h):
          check("t1z", sum(qb(k - s, r) * ar(dl, r) * qi(dl, k - s - r) for r in range(h - s)), Q(0))
          t1_z += 1
  cons = tuple(Q(dl * h) + Q((k - dl + h) ** 2, 4) - Q(h * h, 2) - (Q(h * k) - Q(h * h, 2)) for k, h, dl in ((5, 2, 1), (7, 2, 2), (6, 3, 1)))
  check("cons_id", cons, (Q(1), Q(9, 4), Q(1)))
  return (qc_cnt, emp_cnt, t1_z, cons, (Q(2, 2) - Q(1), Q(2, 3) - Q(1, 2)))


def compute():
  return {"vr": ver_thm11(), "ga": gold_amp(), "mp": mpo_port(), "mc": mpo_cond(), "lf": sq_lift_mem(), "qc": qcauchy_cons()}


EXPECTED = {
  "vr": (6, 6, 1, 26, 8, 6, 0, Q(31, 16), Q(15, 16), Q(5, 16), Q(223, 75), Q(1, 4), Q(121, 18225), 188),
  "ga": (10, 0, 104, 43, 15, (Q(13, 512), Q(3, 256), Q(0, 1)), Q(15, 512), (42, 201, 100), 3, (1, 3, 3, 1), 3, (1, 7, 21, 35), Q(1, 4), Q(204, 83845)),
  "mp": ((3, 3, 1), 0, 4, 0, Q(0, 1), Q(0, 1), Q(1048576, 3), Q(2503483417600000000, 22876792454961), Q(78467662873600000000, 22876792454961), Q(1947253, 531441), 1),
  "mc": (Q(1, 12), Q(5, 96), Q(1, 96), Q(1, 48), Q(1, 1), (2, 2)),
  "lf": (4, 20, 8, 12, 146798592, 5631, (Q(4, 135), Q(2, 75), Q(4, 115)), (Q(4, 1593), Q(1, 600), Q(12, 5635)), Q(11, 975)),
  "qc": (45, 128, 30, (Q(1, 1), Q(9, 4), Q(1, 1)), (Q(0, 1), Q(1, 6))),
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
  print("73X | exact checks |", len(tests), "records |", len(muts), "coords")
  print("1 vr sp", w["vr"][:5], "tr", w["vr"][5:7], "pb", w["vr"][7:13])
  print("1 ga sh", w["ga"][:7], "mr", w["ga"][7:12], "rm", w["ga"][12:])
  print("2 mp ob", w["mp"][:4], "cp", w["mp"][4:7], "bb", w["mp"][7:])
  print("2 mc bd", w["mc"][:4], "sc", w["mc"][4:])
  print("3 lf ok", w["lf"][:4], "cm", w["lf"][4:6], "gn", w["lf"][6:])
  print("3 qc id", w["qc"][:3], "cn", w["qc"][3:])


if __name__ == "__main__":
  main()
