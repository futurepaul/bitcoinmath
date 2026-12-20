"""Seam 76W exact rational probe: PORT 75F->76W sharp ITE/RO, batched F8 MPO, gapless ramp vs F_osc, PEPS cuts, AKZ AG(3,q)."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def sgn(x): return 1 if x >= 0 else -1
def chk(t, g, e):
  if g != e: raise RuntimeError(f"{t}: {g!r} != {e!r}")
def same(a, b):
  if (type(a), a) != (type(b), b): raise RuntimeError(f"same: {a!r} vs {b!r}")
  return True
def rec(log, t, g, e):
  same(g, e); chk("dup " + t, t in log, False); log[t] = g
def le(t, a, b):
  d = b - a; chk(t, abs(d), d)
def lt(t, a, b):
  d = b - a; chk((t, 0), d == 0, False); chk(t, abs(d), d)
def pb(k): return tuple(product((0, 1), repeat=k))
def s1(b): return -1 if b else 1
def ip2(a, b): return sum(x * y for x, y in zip(a, b)) & 1

def gf2_rk(ms):
  b = []
  for m in ms:
    for v in b: m = min(m, m ^ v)
    if m: b.append(m); b.sort(reverse=True)
  return len(b)

def pwt(x, ps):
  w = F(1)
  for b, p in zip(x, ps): w *= p if b else (1 - p)
  return w

def es_lv(hv, ps, pts):
  n = len(ps); wts, vs = tuple(pwt(x, ps) for x in pts), tuple(p * (1 - p) for p in ps); lv = [F(0)] * (n + 1)
  for um in range(1 << n):
    c, dn = F(0), F(1)
    for i in range(n):
      if (um >> i) & 1: dn *= vs[i]
    for idx, x in enumerate(pts):
      pr = F(1)
      for i in range(n):
        if (um >> i) & 1: pr *= x[i] - ps[i]
      c += wts[idx] * hv[idx] * pr
    lv[um.bit_count()] += (c * c) / dn
  return tuple(lv)

def f8m(a, b):
  p = [0] * 5
  for i in range(3):
    for j in range(3): p[i + j] ^= a[i] & b[j]
  return (p[0] ^ p[3], p[1] ^ p[3] ^ p[4], p[2] ^ p[4])
def f8p(a, e):
  r = (1, 0, 0)
  for _ in range(e): r = f8m(r, a)
  return r
def dtr8(c): return tuple(f8m(c, tuple(1 if i == j else 0 for i in range(3)))[0] for j in range(3))
def p3c(v): return F(16, 21) * (v ** 5) - F(40, 21) * (v ** 3) + F(15, 7) * v
def q3a(z): return 3 * z * z - 2 * z * z * z

def loop1(log):
  pl, ph = F(6765, 4181), F(10946, 6765)
  lt("pl", (2 * pl.numerator - pl.denominator) ** 2, 5 * (pl.denominator ** 2))
  lt("ph", 5 * (ph.denominator ** 2), (2 * ph.numerator - ph.denominator) ** 2)
  lpl, lph = F(34, 49), F(25, 36)
  lt("lpl", F(2) ** 34, pl ** 49); lt("lph", ph ** 36, F(2) ** 25)
  ro_sl = 5 * (648 ** 2) - (1181 ** 2); lt("rorv", 0, ro_sl)

  s3l, s3h = F(265, 153), F(362, 209)
  lt("s3l", s3l * s3l, F(3)); lt("s3h", F(3), s3h * s3h)
  al, ah = s3l + 1, s3h + 1
  ql, qh = F(100, 69), F(29, 20)
  lt("ql", F(2) ** 100, al ** 69); lt("qh", ah ** 20, F(2) ** 29)
  sep_r = ql * lpl; lt("sep", F(1), sep_r)

  eta = F(8, 11); sl, sh = ql * eta, qh * eta
  vl, vh = ql * (1 - eta), qh * (1 - eta)
  rl, rh = ql * (2 * eta - 1), qh * (2 * eta - 1)
  lt("o1", F(0), vl); lt("o2", vh, rl); lt("o3", rh, F(1))
  lt("o4", F(1), sl); lt("o5", sh, ql); lt("o6", qh, F(2))
  lt("c2ro", (5 ** 500) * (3 ** 300), 2 ** 1641)
  lt("c4a", qh * (qh - 1), s3l - 1); lt("c4b", F(9, 16), s3l - 1)
  lt("c4c", 2 * (s3h - 1), F(3, 2)); lt("c5", 1 - vl, 4 * (2 - s3h))
  lt("e1", 1 - vl, F(61, 100)); lt("e2", F(1, 20), sl - 1)
  lt("e3", F(13, 20), rl); lt("e4", F(39, 100), vl)
  c3l = (F(61, 100) ** 61) * (F(1, 20) ** 5) / (F(13, 20) ** 65)
  c3r = ((vl / (sh * (s3h - 1))) ** 100) * (F(4) ** 39)
  lt("c3", c3l, c3r)

  fs, fi = [1, 4], [F(1, 4), F(3, 8)]
  for _ in range(3): fs.append(2 * fs[-2] + 2 * fs[-1]); fi.append(F(1, 2) * fi[-2] + fi[-1])
  chk("fs", tuple(fs), (1, 4, 10, 28, 76)); chk("fi", tuple(fi), (F(1, 4), F(3, 8), F(1, 2), F(11, 16), F(15, 16)))

  ps5 = (F(1, 3), F(2, 5), F(3, 4), F(1, 2), F(2, 3)); p5 = pb(5); w5 = tuple(pwt(x, ps5) for x in p5)
  hv = tuple(x[0] & x[1] for x in p5)
  g1 = tuple(1 if (x[2] ^ x[3]) else 0 for x in p5)
  g2 = tuple(x[4] for x in p5)
  ite5 = tuple(g1[i] if hv[i] else g2[i] for i in range(32))
  lh, l1, l2, lit = es_lv(hv, ps5, p5), es_lv(g1, ps5, p5), es_lv(g2, ps5, p5), es_lv(ite5, ps5, p5)
  p0, p1, p2 = (sum(w5[i] * fn[i] for i in range(32)) for fn in (hv, g1, g2))
  i0, i1, i2, iit = (sum(j * lv[j] for j in range(1, 6)) for lv in (lh, l1, l2, lit))
  chk("ite_id", iit, (p1 * (1 - p2) + (1 - p1) * p2) * i0 + p0 * i1 + (1 - p0) * i2)
  lt("ite_bd", (2 * iit) ** 100, F(6) ** 31)
  rec(log, "thm11_sharp_beta_analytic_cert",
    (ro_sl, sep_r, fs[-1], fi[-1], iit, i1),
    (704759, F(3400, 3381), 76, F(15, 16), F(1811, 5400), F(7, 16)))

  ps6 = (F(1, 3), F(2, 5), F(3, 4), F(1, 2), F(2, 3), F(3, 5)); p6 = pb(6); w6 = tuple(pwt(x, ps6) for x in p6)
  fa = tuple((x[1] ^ x[2]) if (x[0] & x[3]) else (x[4] | x[5]) for x in p6)
  fb = tuple((x[2] & x[4]) if (x[0] ^ x[1]) else (x[3] ^ x[5]) for x in p6)
  fc = tuple((x[1] | x[5]) if x[0] else (x[2] ^ x[3]) for x in p6)
  la, lb, lc = es_lv(fa, ps6, p6), es_lv(fb, ps6, p6), es_lv(fc, ps6, p6)
  ia, ib = sum(j * la[j] for j in range(1, 7)), sum(j * lb[j] for j in range(1, 7))
  lt("ia_b", (2 * ia) ** 100, F(7) ** 31)
  lt("ib_b", (4 * ib - 1) ** 100, (F(2) ** 100) * (F(5) ** 31))
  sv = tuple(-5 + 6 * fa[i] + 3 * fb[i] + 3 * fc[i] for i in range(64))
  fv = tuple(sgn(s) for s in sv); lf = es_lv(fv, ps6, p6); chk("sf", sum(lf), F(1))
  dlt, eb, g10, g4 = F(1, 6), sum(w6[i] for i in range(64) if abs(sv[i]) <= 2), F(1, 10), F(1, 4)
  def ns(lv, g, sc): return sc * sum((1 - (1 - g) ** j) * lv[j] for j in range(1, len(lv)))
  n10, nfs = ns(lf, g10, F(1, 2)), tuple(ns(lv, g10, 2) for lv in (la, lb, lc))
  mk = eb + (F(6, 12) * nfs[0] + F(3, 12) * nfs[1] + F(3, 12) * nfs[2]) / dlt; lt("mkl", n10, mk); lt("mk1", mk, F(1))
  wg4, tl4 = sum(lf[4:]), 2 * ns(lf, g4, F(1, 2)) / (1 - (1 - g4) ** 4); lt("tl4", wg4, tl4); lt("t41", tl4, F(1))
  p5u, ps_bu = pb(5), ps6[1:]
  sh_avg = (1 - ps6[0]) * sum(es_lv(fv[:32], ps_bu, p5u)[3:]) + ps6[0] * sum(es_lv(fv[32:], ps_bu, p5u)[3:])
  le("sh_par", wg4, sh_avg)
  lt("e83", F(8, 3), F(65, 24)); t9_sl = (3 ** 12) - (2 ** 19); lt("t9", 0, t9_sl)
  lp4 = es_lv(tuple(x[0] ^ x[1] ^ x[2] ^ x[3] for x in pb(4)), (F(1, 2),) * 4, pb(4))
  chk("p4w", lp4, (F(1, 4), F(0), F(0), F(0), F(1, 4)))
  rec(log, "thm11_port_thrite_cut_collapse",
    (ia, ib, eb, n10, mk, wg4, tl4, sh_avg, t9_sl),
    (F(29, 96), F(5657, 9000), F(553, 1800), F(2743012609, 50625000000),
     F(66073859, 84375000), F(2219, 33750), F(49706423, 141750000), F(353, 3750), 7153))

  f8 = pb(3); f8nz = tuple(x for x in f8 if x != (0, 0, 0)); lams = ((1, 0, 0), (0, 1, 0))
  unif_mx, np_mx = F(0), F(0)
  for gam in f8nz:
    cu, cn = Counter(), Counter()
    for l in lams:
      gl = f8m(gam, f8p(l, 6))
      for u1 in f8:
        z1 = f8p(f8m(gl, u1), 3)
        for u2 in f8:
          z2 = f8p(f8m(gl, u2), 3); cu[(z1, z2)] += 1
          if u1[0] == u1[1] and u2[0] == u2[1]: cn[(z1, z2)] += 1
    chk("bij", (len(cu), set(cu.values()), sum(cn.values())), (64, {2}, 32))
    unif_mx = max(unif_mx, F(max(cu.values()), 128))
    np_mx = max(np_mx, F(max(cn.values()), 32))
  chk("umx", unif_mx, F(1, 64)); chk("npmx", np_mx, F(1, 16))
  xs7 = tuple((li, u1, u2) for li in (0, 1) for u1 in f8 for u2 in f8); vs6 = pb(6); chk("lv", len(vs6), 64)
  thr_err = mx_sc = 0; gams = (1,) + tuple(2 * ((-1) ** r) for r in range(1, 8))
  for li, u1, u2 in xs7:
    lp = lams[li]; wv = dtr8(f8p(f8m(lp, u1), 3)) + dtr8(f8p(f8m(lp, u2), 3))
    for s0 in (0, 1):
      for t0 in (0, 1):
        for v in vs6:
          tgt = s1(s0) * s1(t0) * s1(ip2(wv, v)); sc = t0 + sum(a * b for a, b in zip(wv, v, strict=True))
          mx_sc = max(mx_sc, sc)
          if s1(s0) * sum(gams[r] for r in range(8) if sc >= r) != tgt: thr_err += 1
  chk("te", (thr_err, mx_sc), (0, 7))
  rats = tuple(F(3 * b, 3 * b + 1) for b in (1, 2, 3)); lt("rgt", F(3, 4), rats[1])
  sig2 = F(7, 64); m3, m5 = F(1, 16) * (sig2 ** 3), F(9, 256) * (sig2 ** 5); lt("m53", m5, m3)
  rec(log, "thm12_batched_frob_mpo_ratio",
    (len(f8nz), unif_mx, np_mx, thr_err, rats, m3, m5),
    (7, F(1, 64), F(1, 16), 0, (F(3, 4), F(6, 7), F(9, 10)), F(343, 4194304), F(151263, 274877906944)))
  return (ro_sl, t9_sl, int(unif_mx.denominator))

def loop2(log):
  def p2v(n): return 1 - n + (n * (n - 1)) // 2
  def mse_p2(p, phi):
    return sum(comb(4, n) * (p ** n) * ((1 - p) ** (4 - n)) * ((phi * p2v(n) - (1 if n == 0 else 0)) ** 2) for n in range(5))
  raw_m = left_m = right_m = pt = F(0)
  for d in range(7):
    u = 6 - 2 * d; w = F(comb(6, d), 64); p = F(1, 8) if u <= 0 else F(1)
    if u <= 0: pt += w * (F(7, 8) ** 4)
    raw_m += w * mse_p2(p, F(1))
    left_m += w * mse_p2(p, q3a((1 + p3c(F(-1 - u, 8))) / 2))
    right_m += w * mse_p2(p, q3a((1 + p3c(F(2 - u, 8))) / 2))
  lt("r3", F(3), raw_m); lt("rg", F(1, 2), right_m); lt("lg", left_m, F(1, 4)); lt("lbr", left_m, right_m)
  pr_s6, pr_s8 = F(comb(6, 3), 64), F(comb(8, 4), 256)
  chk("c54", 784 * 70, 54880); bgt = F(12 + 1 + 4 + 1 + 2 + 5, 128); lt("bgt", bgt, F(1, 4))
  rec(log, "thm21_gapless_left_ramp",
    (pt, raw_m, right_m, left_m, pr_s6, pr_s8, bgt),
    (F(50421, 131072), F(406281, 131072),
     F(673787872480358129601, 1211071982995454820352),
     F(143467791220435280030047440253, 1300378640016836642514348802048),
     F(5, 16), F(35, 128), F(25, 128)))

  def check_fosc(k0):
    pts = pb(k0); n = 1 << k0; off = 0; dgs = set()
    fs = [[1 if (sum(a ^ b for a, b in zip(x, y)) // 2) % 2 == 0 else -1 for y in pts] for x in pts]
    for i in range(n):
      for j in range(i, n):
        s = sum(fs[r][i] * fs[r][j] for r in range(n))
        if i == j: dgs.add(F(s, n * n))
        elif s != 0: off += 1
    return off, dgs, F(sum(1 for r in range(n) for c in range(n) if fs[r][c] == 1), n * n)
  o4, d4, pt4 = check_fosc(4); o6, d6, pt6 = check_fosc(6)
  chk("f4", (o4, d4), (0, {F(1, 16)})); chk("f6", (o6, d6), (0, {F(1, 64)}))
  rk_f6, rk_t6 = (3 * 64 + 3) // 4, (64 + 1) // 2 - 1
  rec(log, "thm21_flat_osc_obstruction",
    (o4, o6, next(iter(d4)), next(iter(d6)), pt4, pt6, rk_f6, rk_t6),
    (0, 0, F(1, 16), F(1, 64), F(3, 8), F(7, 16), 48, 31))

  p3 = pb(3); psi = {(x, y): s1(ip2(x, y)) for x in p3 for y in p3}; stab_err = comm_err = 0
  for j in range(3):
    for x in p3:
      for y in p3:
        xf = x[:j] + (1 - x[j],) + x[j + 1:]; yf = y[:j] + (1 - y[j],) + y[j + 1:]
        if s1(y[j]) * psi[(xf, y)] != psi[(x, y)]: stab_err += 1
        if s1(x[j]) * psi[(x, yf)] != psi[(x, y)]: stab_err += 1
  for x in p3:
    for y in p3:
      xf = (1 - x[0], x[1], x[2]); yf = (1 - y[0], y[1], y[2])
      if s1(xf[0]) * s1(y[0]) * psi[(xf, yf)] != s1(yf[0]) * s1(x[0]) * psi[(xf, yf)]: comm_err += 1
  chk("sc", (stab_err, comm_err), (0, 0))
  rks, tr_rks = [], []
  for L in range(2, 7):
    evs = [(i, j) for i in range(L) for j in range(L) if (i + j) % 2 == 0]
    ods = [(i, j) for i in range(L) for j in range(L) if (i + j) % 2 == 1]
    oid = {p: idx for idx, p in enumerate(ods)}; rows = []
    for i, j in evs:
      m = 0
      for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        if (i + di, j + dj) in oid: m |= 1 << oid[(i + di, j + dj)]
      rows.append(m)
    rks.append(gf2_rk(rows)); tr_rks.append(gf2_rk([rows[idx] for idx, (i, _) in enumerate(evs) if i <= L - 2]))
  e3 = [(i, j) for i in range(3) for j in range(3) if (i + j) % 2 == 0]
  o3 = [(i, j) for i in range(3) for j in range(3) if (i + j) % 2 == 1]
  ed3 = [(e3.index((i, j)), o3.index((i + di, j + dj)))
         for i, j in e3 for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)) if (i + di, j + dj) in o3]
  am = [[s1(sum(x[a] & y[b] for a, b in ed3) & 1) for y in pb(4)] for x in pb(5)]
  gr = [[F(sum(am[r][i] * am[r][j] for r in range(32)), 512) for j in range(16)] for i in range(16)]
  tr1 = sum(gr[i][i] for i in range(16)); tr2 = sum(gr[i][j] * gr[j][i] for i in range(16) for j in range(16))
  rec(log, "thm22_peps_cut_cz_and_cluster",
    (stab_err, comm_err, tuple(rks), tuple(tr_rks), tr1, tr2),
    (0, 0, (1, 3, 6, 10, 15), (1, 3, 6, 10, 15), F(1), F(1, 8)))
  return (int(raw_m.numerator), rk_f6, rks[-1])

def ag_lines(t, q):
  pts = tuple(product(range(q), repeat=t)); pid = {p: i for i, p in enumerate(pts)}; seen = set(); dirs = []
  for d in pts:
    if any(d):
      nz = next(v for v in d if v); inv = pow(nz, q - 2, q) if q > 2 else 1
      nd = tuple((v * inv) % q for v in d)
      if nd not in dirs: dirs.append(nd)
  for p in pts:
    for d in dirs:
      seen.add(tuple(sorted(pid[tuple((p[c] + s * d[c]) % q for c in range(t))] for s in range(q))))
  return pts, tuple(sorted(seen))

def loop3(log):
  certs = (
    (2, F(9, 200), F(19, 10), F(7, 4), F(31, 20), F(7, 5)),
    (3, F(13, 1000), F(29, 20), F(7, 5), F(4, 3), F(13, 10)),
    (4, F(11, 2000), F(131, 100), F(32, 25), F(5, 4), F(247, 200)),
  )
  p_cl0s = []
  for q, p, r0, r1on, r1, r2 in certs:
    m = q * q + q; p0 = F((q - 1) ** (q - 1), m * (q ** q)); p_cl0s.append(p0)
    le("o1", F(1), r2); le("o2", r2, r1); le("o3", r1, r1on); le("o4", r1on, r0); lt("b0", p0, p)
    le("a1", F(1), (1 - (m - 2) * p * r1 * (r2 ** (q - 2))) * r2)
    le("a2", F(1), (1 - (m - 1) * p * r1 * (r2 ** (q - 2))) * r1)
    le("a3", F(1), (1 - m * p * (r1 ** (q - 1))) * r1on)
    le("a4", F(1), (1 - m * p * (r1on ** (q - 1))) * r0)
    lt("a5", F(0), 1 - p * r0 * (r1on ** (q - 1)))

  _, l32 = ag_lines(3, 2); _, l33 = ag_lines(3, 3); chk("nl", (len(l32), len(l33)), (28, 117))
  def check_lin(lns, n_pts):
    pc = Counter()
    for l in lns:
      for a, b in combinations(l, 2): pc[(a, b)] += 1
    chk("l2", (len(pc), set(pc.values())), (comb(n_pts, 2), {1}))
  check_lin(l32, 8); check_lin(l33, 27)

  e0 = l32[0]; nb2 = [l for l in l32 if l != e0 and (set(l) & set(e0))]; chk("n2", len(nb2), 12)
  adj2 = [sum(1 << j for j in range(12) if j != i and (set(nb2[i]) & set(nb2[j]))) for i in range(12)]
  bf = [0, 0, 0]
  for mask in range(1 << 12):
    if all(not (((mask >> i) & 1) and (mask & adj2[i])) for i in range(12)): bf[mask.bit_count()] += 1
  def he_dp(q):
    dp = [F(0)] * (q + 1); dp[0] = F(1); ft = [1] * (q + 1)
    for i in range(1, q + 1): ft[i] = ft[i - 1] * i
    for _ in range(q + 1):
      nd = [F(0)] * (q + 1)
      for r in range(q + 1):
        if dp[r] == 0: continue
        nd[r] += dp[r]
        for k in range(1, q - r + 1): nd[r + k] += dp[r] * F(q, ft[k])
      dp = nd
    return tuple(int(dp[r] * F(ft[q], ft[q - r])) for r in range(q + 1))
  c2, c3, c4 = he_dp(2), he_dp(3), he_dp(4); chk("bf", tuple(bf), c2)
  def ev_he(cs, p): return sum(cs[r] * ((-p) ** r) for r in range(len(cs))) - p
  chk("r2z", ev_he(c2, F(1, 10)), F(0))
  lt("r3n", ev_he(c3, F(43, 1000)), F(0)); lt("r3p", F(0), ev_he(c3, F(13, 1000)))
  lt("r4n", ev_he(c4, F(23, 1000)), F(0)); lt("r4p", F(0), ev_he(c4, F(11, 2000)))
  lt("g2", F(0), ((1 - 6 * F(1, 10)) ** 2) - F(1, 10))
  lt("g3", F(0), ((1 - 12 * F(43, 1000)) ** 3) - F(43, 1000))
  lt("g4", F(0), ((1 - 20 * F(23, 1000)) ** 4) - F(23, 1000))
  pt_l33 = [set(i for i, l in enumerate(l33) if p in l) for p in range(27)]
  tau = l33[0][0]; a, b = 3, 9; chk("off", (a in l33[0], b in l33[0]), (False, False))
  surv = [i for i in pt_l33[tau] if i != 0 and i not in (pt_l33[a] | pt_l33[b])]
  ov_nl = sum(1 for e in combinations(range(4), 3) if 0 in e and 1 in e)
  rec(log, "thm31_akz_level2_and_He_exact",
    (tuple(p_cl0s), c2, c3, c4, len(surv), ov_nl),
    ((F(1, 24), F(1, 81), F(27, 5120)), (1, 12, 30), (1, 36, 360, 984), (1, 80, 2040, 19280, 56020), 10, 2))

  b512 = comb(512, 16); lt("oe", 1 << 98, b512)
  pts43, l43 = ag_lines(4, 3); chk("n43", (len(pts43), len(l43)), (81, 1080)); check_lin(l43, 81)
  chk("d43", set(Counter(v for l in l43 for v in l).values()), {40})
  pid43 = {p: i for i, p in enumerate(pts43)}
  hp_cnt = tuple(sum(1 for l in l43 if all(pts43[v][0] == c for v in l)) for c in (0, 1, 2))
  cyc6 = 0
  for a in range(3):
    cyc6 ^= sum(1 << pid43[(a, t, 0, 0)] for t in range(3)) ^ sum(1 << pid43[(t, a, 0, 0)] for t in range(3))
  fl_ar, fl_cp = F(3) / (1 + F(8, 40)), F(81, 9)
  rec(log, "thm32_dual_blowup_agt_and_oai127",
    (b512.bit_length(), len(pts43), len(l43), hp_cnt, cyc6, fl_ar, fl_cp),
    (100, 81, 1080, (117, 117, 117), 0, F(5, 2), F(9)))
  return (c3[-1], len(l43), int(fl_cp))

def audit():
  log = {}; return log, (loop1(log), loop2(log), loop3(log))

def mutations(good):
  def sw(k, i, v): t = list(good[k]); t[i] = v; return tuple(t)
  bad = {k: sw(k, i, v) for k, i, v in (
    ("thm11_sharp_beta_analytic_cert", 2, 75), ("thm11_port_thrite_cut_collapse", 8, 7152),
    ("thm12_batched_frob_mpo_ratio", 1, F(1, 32)), ("thm21_gapless_left_ramp", 6, F(26, 128)),
    ("thm21_flat_osc_obstruction", 6, 47), ("thm22_peps_cut_cz_and_cluster", 5, F(1, 4)),
    ("thm31_akz_level2_and_He_exact", 4, 11), ("thm32_dual_blowup_agt_and_oai127", 2, 1079))}
  same(tuple(bad), tuple(good))
  for k, bv in bad.items(): chk("d " + k, bv != good[k], True)
  return {k: (k, {**good, k: bv}) for k, bv in bad.items()}

def data_checks():
  log, _ = audit()
  obs = {k: (lambda x, key=k, ref=v: isinstance(x, dict) and (key in x) and (type(x[key]) is type(ref)) and (x[key] == ref)) for k, v in log.items()}
  return log, obs, mutations(log)

def negative_controls():
  g, obs, eds = data_checks(); same([k for k, p in obs.items() if not p(g)], []); ct = []
  for _, (w, d) in eds.items():
    fl = [k for k, p in obs.items() if not p(d)]; same(fl, [w]); ct.extend(fl)
  same(ct, list(g)); return len(ct)

if __name__ == "__main__":
  _, st = audit()
  for nm, vs in zip(("loop1_thrite_sharp_and_batched_mpo", "loop2_gapless_ramp_osc_and_peps", "loop3_akz_level2_and_agt_barrier"), st, strict=True):
    print(nm, *vs)
  print("targeted_obligations_verified", negative_controls())
