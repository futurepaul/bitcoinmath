"""Seam 79N v2. Exact finite checks, including conditional width arithmetic."""
from fractions import Fraction as Q
from itertools import combinations as C, permutations as P, product as PR

R = range
def check(c, n):
  if c is not True: raise RuntimeError(n)
def same(o, e, n):
  if o != e: raise RuntimeError((n, o, e))
def is_pos(q): return q > 0
def pos(q, n): check(is_pos(q), n)
def ceil_q(q): return -(-q.numerator // q.denominator)
def dot(a, b): return sum(x * y for x, y in zip(a, b))

def q_rank(rows):
  if not rows: return 0
  n, bs = len(rows[0]), {}
  for vec in rows:
    cur = [Q(v) for v in vec]
    for pr in sorted(bs):
      f = cur[pr]
      if f:
        bc = bs[pr]
        for r in R(pr, n): cur[r] -= f * bc[r]
    nz = next((r for r, v in enumerate(cur) if v), -1)
    if nz >= 0:
      inv = Q(1) / cur[nz]
      bs[nz] = tuple(v * inv for v in cur)
  return len(bs)

def mat_psd(mat):
  n, a = len(mat), [[Q(v) for v in r] for r in mat]
  for i in R(n):
    if a[i][i] < 0: return False
    if a[i][i] == 0:
      if any(a[i][j] != 0 for j in R(i, n)): return False
      continue
    pv = a[i][i]
    for r in R(i + 1, n):
      f = a[r][i] / pv
      if f:
        for c in R(i + 1, n): a[r][c] -= f * a[i][c]
  return True

def mat_mul(x, y):
  n, m, p = len(x), len(y), len(y[0])
  return [[sum(x[i][k] * y[k][j] for k in R(m)) for j in R(p)] for i in R(n)]

def perm_mat(mat):
  n = len(mat)
  if n == 0: return Q(1)
  tot = 0
  for p in P(R(n)):
    pr = 1
    for i in R(n):
      pr *= mat[i][p[i]]
      if not pr: break
    tot += pr
  return tot

def bk_mat(rm, sm, k):
  d = len(rm)
  sk, sdk = list(C(R(d), k)), list(C(R(d), d - k))
  return [[perm_mat([[rm[r][c] for c in ii] + [sm[r][c] for c in jj] for r in R(d)]) for jj in sdk] for ii in sk]

def probe_loop1():
  # Maximal integer d0 allowed by both width bounds.
  q, h = 1 << 256, 257
  lengths = []
  for a in (8, 9):
    ast = Q(8 * a + 1, 8)
    for mc in R(1, 31):
      nt = min(Q(1, 2), Q(2, mc))
      w = Q(4, mc) - nt
      cap = Q(q+1, max(4, mc))
      d0 = int(cap) - 2
      lower = (q+1)*nt - d0 - 1 - Q(3,256)
      same(lower - cap - (cap - int(cap)), Q(253,256), "floor")
      check(cap >= d0 + 2, "d0")
      same((q+1)*nt, 2*cap, "cap")
      t = ceil_q(ast / w)
      check(t <= 5 * mc - 1, "l1t")
      if mc <= 3: lengths.append(t)
  same(lengths, [3,6,10,3,7,11], "small")
  # At e=256 the exact log ceiling is rational.
  a9q = 9*(q+1)*h
  ceiling = Q(q**3 * (1<<64), (1<<30)*h) - a9q
  for bgt in (6*(q**3*h-1), 10*(q**3*h-1), ceil_q(ceiling)-1, ceil_q(ceiling)):
    rr = (1<<30)*q*h*(a9q+bgt)
    same(q**4 < rr < q**4*(1<<64), bgt < ceiling, "log")
  check(10*q**3*h < ceiling, "tail")
  for k in R(2, 31):
    check(5 * (k - 1) * (2 * k + 6) <= 16 * k * k, "l1h")
  e0, h0 = 256, 257
  check((1 << 37) * (h0 ** 3) < (1 << 62), "a8r")
  check((1 << 37) * (241 ** 3) > (1 << 60), "a8s")
  mg8 = Q(1, 2) - (Q(1, 4) + Q(3, e0) + Q(1, 8))
  same(mg8, Q(29, 256), "mg8")
  check((1 << 42) * (h0 ** 2) < (1 << 64), "a9r")
  check(64 * h0 < (1 << 64), "a9l")
  for k in R(2, 31):
    slack = 288*k*k - 25*(k-1)*(11*k)
    same(slack, k*(13*k+275), "a9m")
  width = 50
  same(Q(5, width) * Q(5, 4), Q(1, 8), "a9w")
  q16, a9, h16 = 16, 9, 5
  av = a9 * (q16 + 1) * h16
  bv = av * av
  same((av, bv), (765, 585225), "a9ab")
  p16, r16 = 8192 * (av + bv), (1 << 30) * q16 * h16 * (av + bv)
  check(Q((4 * p16 + h16) * 256, Q(r16, 64 * h16)) < Q(1, q16), "a9f")
  for s in (1, (q+1)//50):
    check(5 + s*(6*s*q-1).bit_length() <= 3*256*s <= 16*(q+1), "grid_bits")
    for scale in (1, Q(3,2), q):
      check(2*ceil_q(Q(s*scale*7))+1 <= 6*s*scale*7, "grid_size")
  ambs = set()
  for bits in R(32):
    es = [Q((bits >> r) & 1, 4) for r in R(5)]
    fals = tuple(x for x in R(5) if all((Q(1, 8) if x == r else Q(0)) <= es[r] for r in R(5)))
    ambs.add(fals)
  same(len(ambs), 32, "rsg")
  same(Q(1, 16) + Q(1, 4) + Q(3, 256) + Q(1, 8), Q(115, 256), "rsm")
  d24 = [(c0, 3 - c0) for c0 in R(4)]
  same(len(d24), 4, "d24")
  for c1, c2 in PR(d24, repeat=2):
    if c1 != c2: check(c1[0] > c2[0] or c1[1] > c2[1], "d24a")
  tot3 = len(d24) ** 3
  cov0 = 4 * (2 ** 3)
  cov1 = 4 * (1 + 3 * 3)
  cov3 = 4 * (3 ** 3)
  same((tot3, cov0 < tot3, cov1, cov3 >= tot3), (64, True, 40, True), "adc")
  frac_b = Q(cov1, tot3)
  same(frac_b, Q(5, 8), "adf")
  rows16 = list(PR(R(1,5), repeat=2))
  ok_ct, fp_ct = 0, 0
  for g1, g2 in PR(R(1, 5), repeat=2):
    fals = {(x1, x2) for x1, x2 in rows16 if x1 <= g1 and x2 <= g2}
    levels = sorted({x for x,y in rows16})
    cut = sum(x <= g1 for x in levels)
    first = sorted((p for p in rows16 if p[0] in levels[:cut]), key=lambda p:p[1])
    order = first + [p for p in rows16 if p not in first]
    pref = set(order[:sum(y <= g2 for x,y in first)])
    if pref - fals: fp_ct += 1
    if pref == fals: ok_ct += 1
  pi_st = sorted(rows16, key=lambda p: (p[0], p[1]))
  st_hit = 0
  for c0, c1 in d24:
    rc = {(x1, x2) for x1, x2 in rows16 if x1 <= c0 + 1 and x2 <= c1 + 1}
    pf = set()
    for p in pi_st:
      if p in rc: pf.add(p)
      else: break
    if (c0 + 1, c1 + 1) in pf: st_hit += 1
  same((fp_ct, ok_ct, st_hit), (0, 16, 1), "ads")
  ad_tot = ok_ct * 16
  same(ad_tot, 256, "adt")
  lams = (Q(4), Q(8, 3), Q(4, 3), Q(0))
  seq = (((0, 1, 0), 1), ((1, 1, 0), 1), ((1, 0, 0), 0), ((0, 0, 1), 2))
  ws = [[], [], []]
  for v, ti in seq:
    check(q_rank(ws[ti] + [v]) > q_rank(ws[ti]), "rdv")
    for j in R(ti, 3): ws[j].append(v)
  ds = [q_rank([v for v, ti in seq if ti <= i]) for i in R(3)]
  sc = [sum(1 for _, ti in seq if ti == i) for i in R(3)]
  same((ds, sc), ([1, 2, 3], [1, 2, 1]), "rdo")
  lam_star = sum(lams[i] * (ds[i] - (ds[i - 1] if i > 0 else 0)) for i in R(3))
  g_sum = sum(lams[ti] - lams[ti + 1] for _, ti in seq)
  surp = sum((lams[i] - lams[i + 1]) * (ds[i] - sc[i]) for i in R(3))
  same((lam_star - g_sum, surp), (Q(8, 3), Q(8, 3)), "rd0")
  return (mg8, width, len(ambs), frac_b, ad_tot, surp, tuple(lengths), ceil_q(ceiling) > 10*q**3*h)

def probe_loop2():
  for rv in R(2, 7):
    zr = [[Q(1 - rv if i == 0 and j == 0 else (1 if i == j else 0)) for j in R(rv)] for i in R(rv)]
    tr_z = sum(zr[i][i] for i in R(rv))
    frob2 = sum(zr[i][j] * zr[i][j] for i, j in PR(R(rv), repeat=2))
    lmin = Q(1 - rv)
    same((tr_z, rv * lmin * lmin, (rv - 1) * frob2), (Q(0), Q(rv * (rv - 1) * (rv - 1)), Q(rv * (rv - 1) * (rv - 1))), f"tg{rv}")
  # B = J + I/2, r=2. Endpoint b*=7/6 drops one dimension.
  residual = [[Q(i==j,2)-Q(1,6) for i in R(3)] for j in R(3)]
  same((q_rank(residual),mat_psd(residual)), (2,True), "endpoint")
  b = ((1,1),(1,9))
  ratio = sum(Q(row[i],sum(row)) for i,row in enumerate(b))
  same((ratio, sum(row[i] for i,row in enumerate(b))//2), (Q(7,5),5), "row")
  j4_m = Q(3, 2) - Q(390, 361)
  j6_m = Q(6, 5) - Q(39140, 37249)
  same((j4_m, j6_m > 0), (Q(303, 722), True), "tgj")
  for nv in R(2, 7):
    cs = nv * (nv - 2)
    same(Q(nv * (cs + 1), cs + nv), Q(nv - 1), f"ci{nv}")
    pos(Q(nv * (cs + 2), cs + 1 + nv) - Q(nv - 1), f"cj{nv}")
  lb4 = Q(4 * 10, 9 + 4)
  same(lb4, Q(40, 13), "lb4")
  u4 = ((2, 2, 2), (2, -2, -2), (-2, 2, -2), (-2, -2, 2))
  for tv, ec in ((Q(1), Q(8)), (Q(1, 2), Q(4, 5))):
    xs = []
    for u in u4:
      xi = [[(Q(1) - tv) * Q(1, 3) * (1 if a == b else 0) + tv * Q(u[a] * u[b], 12) for b in R(3)] for a in R(3)]
      check(mat_psd(xi), "x4p")
      xs.append(xi)
    g4 = [[sum(xs[i][a][b] * xs[j][a][b] for a, b in PR(R(3), repeat=2)) for j in R(4)] for i in R(4)]
    off = g4[0][1]
    pos(off, "g4o")
    for i, j in PR(R(4), repeat=2):
      same(g4[i][j] / off, ec + 1 if i == j else Q(1), "g4m")
  u3, v3 = ((2, 0), (-1, 1), (-1, -1)), ((2, 0), (-1, 3), (-1, -3))
  for i, j in PR(R(3), repeat=2):
    ui = [[Q(u3[i][a] * u3[i][b]) for b in R(2)] for a in R(2)]
    vj = [[Q(v3[j][a] * v3[j][b]) for b in R(2)] for a in R(2)]
    same((mat_psd(ui), mat_psd(vj)), (True, True), "n3p")
    same(sum(ui[a][b] * vj[a][b] for a, b in PR(R(2), repeat=2)), Q(16 if i == j else 4), "n3m")
  m16 = ((1, 1, 33, 97), (33, 1, 1, 33), (97, 33, 1, 1))
  same(q_rank(m16), 3, "S0")
  pf16 = max(sum(Q(m16[i][pj[i]], sum(m16[i])) for i in R(3)) for pj in P(R(4), 3))
  same((pf16, pf16 < 3), (Q(3331, 2244), True), "pf16")
  nc = 28
  ac = [[0] * nc for _ in R(nc)]
  for i in R(7):
    for t in (1, 2, 3):
      u, v = i * 4, i * 4 + t
      ac[u][v] = ac[v][u] = 1
      w1, w2 = ((i + t) % 7) * 4 + t, ((i - t) % 7) * 4 + t
      ac[v][w1] = ac[w1][v] = ac[v][w2] = ac[w2][v] = 1
  for r in ac: same(sum(r), 3, "cxd")
  a2 = mat_mul(ac, ac)
  p1 = [[ac[i][j] - (3 if i == j else 0) for j in R(nc)] for i in R(nc)]
  p2 = [[ac[i][j] - (2 if i == j else 0) for j in R(nc)] for i in R(nc)]
  p3 = [[ac[i][j] + (1 if i == j else 0) for j in R(nc)] for i in R(nc)]
  p4 = [[a2[i][j] + 2 * ac[i][j] - (1 if i == j else 0) for j in R(nc)] for i in R(nc)]
  zp = mat_mul(mat_mul(p1, p2), mat_mul(p3, p4))
  check(all(v == 0 for r in zp for v in r), "cxp")
  m_hi = [[Q(59, 10) * (1 if i == j else 0) - Q(a2[i][j]) + Q(9, nc) for j in R(nc)] for i in R(nc)]
  m_lo = [[Q(582, 100) * (1 if i == j else 0) - Q(a2[i][j]) + Q(9, nc) for j in R(nc)] for i in R(nc)]
  same((mat_psd(m_hi), mat_psd(m_lo)), (True, False), "cxs")
  mcox = [[Q(ac[i][j]) + Q(1, nc) for j in R(nc)] for i in R(nc)]
  same(q_rank(mcox), 28, "cxr")
  cxlb = Q(nc + 1, 4)
  same((cxlb, ceil_q(cxlb) > 7, 7 * 8 // 2), (Q(29, 4), True, 28), "cxl")
  rows = [4*i+j for i in R(7) for j in (0,2)]
  cols = [4*i+j for i in R(7) for j in (1,0)]
  block = [[mcox[i][j] for j in cols] for i in rows]
  same(block, [[(i==j)+Q(1,28) for j in R(14)] for i in R(14)], "block")
  cert = ceil_q(sum(row[i]/sum(row) for i,row in enumerate(block)))
  same(cert, 10, "cox")
  n4, mg = 16, [[0] * 16 for _ in R(16)]
  for x, y in PR(R(4), repeat=2):
    u = x * 4 + y
    for nx, ny in ((x+2*y,y),(x-2*y,y),(x+2*y+1,y),(x-2*y-1,y),(x,y+2*x),(x,y-2*x),(x,y+2*x+1),(x,y-2*x-1)):
      mg[u][(nx % 4) * 4 + (ny % 4)] += 1
  for i in R(n4): same((sum(mg[i]), all(mg[i][j] == mg[j][i] for j in R(n4))), (8, True), "mgd")
  mg2 = mat_mul(mg, mg)
  check(mat_psd([[Q(50 if i == j else 0) - Q(mg2[i][j]) + Q(64, n4) for j in R(n4)] for i in R(n4)]), "mgs")
  rho = Q(1, 4)
  for x, y, z in PR((0, 1), repeat=3):
    f, g, h = (1, 1 - 2 * (x ^ y)), (1, 1), (1, 1 - 2 * z)
    val = Q(dot(f, [a * b for a, b in zip(g, h)]), 2)
    same(val, Q(1 if (x ^ y ^ z) == 0 else 0), "e2v")
    u = [[Q(f[a] * f[b], 4) for b in R(2)] + [Q(0)] for a in R(2)] + [[Q(0), Q(0), rho]]
    v = [[Q(g[a] * g[b]) for b in R(2)] + [Q(0)] for a in R(2)] + [[Q(0), Q(0), Q(1)]]
    w = [[Q(h[a] * h[b]) for b in R(2)] + [Q(0)] for a in R(2)] + [[Q(0), Q(0), Q(1)]]
    same((mat_psd(u), mat_psd(v), mat_psd(w)), (True, True, True), "e2p")
    ip = sum(u[a][b] * v[a][b] * w[a][b] for a, b in PR(R(3), repeat=2))
    same(ip, val + rho, "e2i")
  nw = 1 << 20
  rw = nw // 80
  check(11 * Q(nw, rw) < 1024, "w3l")
  w3 = Q(30 * rw, nw)
  same((w3, w3 < 1), (Q(196605, 524288), True), "w3r")
  ep9 = Q(1, 64)
  lb9 = Q(9) * (1 + ep9) / (1 + 9 * ep9)
  same((lb9, lb9 > 8), (Q(585, 73), True), "z9l")
  p9 = ({0, 1, 3, 4}, {2, 5, 6}, {7, 8})
  same(sum(len(s) for s in p9), 9, "z9c")
  for s in p9:
    for a, b in PR(s, repeat=2):
      if a != b: check(((2 * b - a) % 9) not in s or (2 * b - a) % 9 in (a, b), "z9a")
  m9 = 0
  for x, y, z in PR(R(9), repeat=3):
    u, v, w = (2 * x + y) % 9, (x - z) % 9, (-y - 2 * z) % 9
    ev = sum(1 for s in p9 if u in s and v in s and w in s)
    same(ev, 1 if (x + y + z) % 9 == 0 else 0, "z9e")
    m9 += 1
  same(m9, 729, "z9t")
  # Hales-Jewett square on a common binary mask.
  for x,y,d in PR(R(4),R(4),R(1,4)):
    even, odd = [], []
    for a,b,c in PR((0,d),repeat=3):
      v = (x^a,y^b,x^y^c)
      (odd if a^b^c else even).append(v)
      same(v[0]^v[1]^v[2], a^b^c, "mask")
    for i,j in C(R(3),2):
      same(sorted((v[i],v[j]) for v in even), sorted((v[i],v[j]) for v in odd), "pairs")
  nz7 = sum(1 for a, b, c in PR((0, 1), repeat=3) if (a + b + c) % 5 != 0)
  same(nz7, 7, "c5v")
  e5, mx5 = Q(1, 10), Q(0)
  for x in R(1, 6):
    for y, z in PR(R(5), repeat=2):
      tot = Q(0)
      for s in (5, 10):
        d1 = (x - s) ** 2 + 2 * x * y + 200 - 2 * s * s
        d2 = (y - s) ** 2 + 2 * y * z
        d3 = (z - s) ** 2 + 2 * z * x
        check(min(d1, d2, d3) >= 1, "d5e")
        tot += (e5 ** (d1 + d2 + d3 - 200))
      err = abs(tot - (Q(1) if (x + y + z) % 5 == 0 else Q(0)))
      if err > mx5: mx5 = err
  check(mx5 < Q(1, 5), "d5m")
  pts3 = list(PR(R(3), repeat=2))
  c3 = [(3 * x + y, 3 * ((x + d) % 3) + y, 3 * x + ((y + d) % 3)) for x, y in pts3 for d in (1, 2)]
  mx_cf3 = max(m.bit_count() for m in R(512) if all(not (((m >> a) & 1) and ((m >> b) & 1) and ((m >> c) & 1)) for a, b, c in c3))
  same(mx_cf3, 6, "cf3")
  g3_1 = Q(sum(1 for x, y, z in PR(R(8), repeat=3) if ((x & y & z).bit_count() & 1) == 1), 512)
  same((g3_1, Q(1 - Q(3, 4) ** 3, 2)), (Q(37, 128), Q(37, 128)), "g3p")
  return (j4_m, lb4, cxlb, w3, lb9, g3_1, cert, ratio)

def probe_loop3():
  degs = (0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 1, 2)
  tm = [[Q(0)] * 12 for _ in R(12)]
  for i in (0, 1, 2, 4, 5, 7, 8, 10): tm[i + 1][i] = Q(1)
  sm = [[Q(1 if i == j else 0) for j in R(12)] for i in R(12)]
  si = [[Q(1 if i == j else 0) for j in R(12)] for i in R(12)]
  for a, b in ((0, 7), (1, 4), (4, 8), (8, 10), (2, 5), (5, 9), (9, 11), (3, 6)):
    for j in R(12): sm[a][j] += sm[b][j]
    for i in R(12): si[i][b] -= si[i][a]
  same(mat_mul(sm, si), [[Q(1 if i == j else 0) for j in R(12)] for i in R(12)], "tsm")
  t1 = mat_mul(mat_mul(sm, tm), si)
  t2 = mat_mul(t1, t1)
  t3 = mat_mul(t2, t1)
  t4 = mat_mul(t3, t1)
  same((all(v == 0 for r in t4 for v in r), any(v != 0 for r in t3 for v in r)), (True, True), "tm4")
  hv = [sum(1 for dg in degs if dg == k) for k in R(4)]
  same(hv, [2, 4, 4, 2], "tmh")
  q_dims = {}
  for rv, mat_r in ((1, t1), (2, t2), (3, t3)):
    im_k = []
    for k in R(4):
      cols = [[mat_r[i][j] for i in R(12) if degs[i] == k] for j in R(12) if degs[j] == k - rv]
      im_k.append(q_rank(cols) if cols else 0)
    qk = [hv[k] - im_k[k] for k in R(4)]
    q_dims[rv] = qk
    for tv in (Q(1, 2), Q(1), Q(2)):
      lhs = sum(qk[k] * (tv ** k) for k in R(4))
      rhs = (sum(tv ** j for j in R(rv)) / sum(tv ** j for j in R(4))) * sum(hv[k] * (tv ** k) for k in R(4))
      check(lhs >= rhs, f"tmi{rv}")
  same((q_dims[1], q_dims[2], q_dims[3]), ([2, 2, 0, 0], [2, 4, 2, 0], [2, 4, 4, 1]), "tmq")
  ht2 = sum(q_dims[2])
  same(ht2, 8, "tm8")
  sums = []
  for d, al in ((3, Q(1)), (4, Q(2)), (5, Q(1))):
    rm = [[al if (i - j) % d == 1 else (Q(1) if i == j else Q(0)) for j in R(d)] for i in R(d)]
    id_m = [[Q(1 if i == j else 0) for j in R(d)] for i in R(d)]
    same(q_rank(rm), d, f"crd{d}")
    for j in R(d): same(sum(1 for i in R(d) if rm[i][j] != 0), 2, f"crs{d}")
    rks = [q_rank(bk_mat(rm, id_m, k)) for k in R(d + 1)]
    check(sum(rks) >= Q(4, 3) ** d, f"crl{d}")
    sums.append(sum(rks))
  same(sums, [6, 16, 24], "crc")
  r5 = [[Q(1 if i == j or (i - j) % 5 == 1 else 0) for j in R(5)] for i in R(5)]
  i5 = [[Q(1 if i == j else 0) for j in R(5)] for i in R(5)]
  b53 = bk_mat(r5, i5, 3)
  same((q_rank(b53), q_rank([[v + Q(1, 4) for v in row] for row in b53])), (10, 10), "c5s")
  r4 = [[Q(1 if i == j else (2 if (i, j) == (0, 1) else 0)) for j in R(4)] for i in R(4)]
  s4 = [[Q(1 if i == j else (1 if (i, j) in ((0, 1), (2, 3)) else 0)) for j in R(4)] for i in R(4)]
  rks4 = [q_rank(bk_mat(r4, s4, k)) for k in R(5)]
  lb_ta = Q(16) * (Q(2, 3) + Q(4, 9) - 1)
  b42 = bk_mat(r4, s4, 2)
  same((rks4, lb_ta, sum(rks4) >= lb_ta, q_rank([[v + Q(1, 4) for v in row] for row in b42])), ([1, 4, 6, 4, 1], Q(16, 9), True, 6), "ta4")
  # Scale after computing integer permanents.
  totals = []
  for n in (1,2):
    d = 3*n
    rm = [[int(i==j) for j in R(d)] for i in R(d)]
    sm = [[int(i//3==j//3 and (i-j)%3 in (0,1)) for j in R(d)] for i in R(d)]
    edges = [[2*c[i]*c[j] for i,j in C(R(d),2)] for c in zip(*sm)]
    same((q_rank(sm), q_rank(edges)), (d,d), "cycle3")
    ranks = []
    for k in R(d+1):
      block = [[Q(v,16**d) for v in row] for row in bk_mat(rm,sm,k)]
      check(max(map(max,block)) <= Q(1,8**d), "scale")
      ranks.append(q_rank(block))
    if n == 1: same(ranks, [1,1,3,1], "block3")
    same(sum(ranks), 6**n, "blocks")
    totals.append(sum(ranks))
  dense = ((3,2,2),(2,2,1),(2,1,2))
  squares = [[2*col[i]*col[j] for i,j in C(R(3),2)] for col in zip(*dense)]
  same((q_rank(dense),q_rank(squares)), (3,2), "dense")
  # Multiplication by (2x+y+z)^2 in the squarefree mask basis.
  mul = [[0]*8 for _ in R(8)]
  for j in R(8):
    for mask,coef in ((3,4),(5,4),(6,2)):
      if not j & mask: mul[j|mask][j] = coef
  same(8-q_rank(mul), 6, "quotient")
  c12 = dot(mul[7], (0,2,1,0,1,0,0,0))
  same((c12, c12 % 3, Q(2, 4) < Q(2, 3)), (12, 0, True), "o1c")
  gaps = []
  for rk_v, lower_cert in ((3, 3), (4, 4), (28, 10)):
    r0 = next(r for r in R(1, 20) if r * (r + 1) // 2 >= rk_v)
    check(lower_cert > r0, "o2g")
    gaps.append(r0)
  same(gaps, [2, 3, 7], "o2v")
  t_o2 = tuple(gaps)
  mm = [[Q(((i - j) * (i - j - 1)) ** 2) for j in R(6)] for i in R(6)]
  same(q_rank(mm), 5, "o3r")
  for i, j in PR(R(6), repeat=2):
    ui, vj = (i * i - i, i, 1), (1, -2 * j, j * j + j)
    um = [[Q(ui[a] * ui[b]) for b in R(3)] for a in R(3)]
    vm = [[Q(vj[a] * vj[b]) for b in R(3)] for a in R(3)]
    same((mat_psd(um), mat_psd(vm)), (True, True), "o3p")
    same(sum(um[a][b] * vm[a][b] for a, b in PR(R(3), repeat=2)), mm[i][j], "o3i")
  t_o3 = (5, 3)
  return (ht2, sums[-1], lb_ta, c12, t_o2, t_o3, tuple(totals))

def negative_controls(w):
  errors = (Q(1,4),40,16,Q(1,2),128,Q(4,3),(3,7,11)*2,False,
            Q(1,2),3,7,1,8,Q(1,4),8,5,
            6,11,Q(8,3),0,(3,4,10),(5,5),(6,35))
  return {"bad_"+k:(k,{**w,k:v}) for k,v in zip(w,errors,strict=True)}

def data_checks():
  keys = ("margin width ambients coverage cuts surplus lengths ceiling "
          "gram threshold matching warren shared gip coxeter row "
          "graded cycle twoarm cube floors square blocks").split()
  vals = probe_loop1() + probe_loop2() + probe_loop3()
  expected = (Q(29,256),50,32,Q(5,8),256,Q(8,3),(3,6,10,3,7,11),True,
              Q(303,722),Q(40,13),Q(29,4),Q(196605,524288),Q(585,73),Q(37,128),10,Q(7,5),
              8,24,Q(16,9),12,(2,3,7),(5,3),(6,36))
  w = dict(zip(keys,vals,strict=True))
  rules = {k:(lambda d,key=k,val=v: d[key]==val) for k,v in zip(keys,expected,strict=True)}
  return w, rules, negative_controls(w)

def main():
  same((is_pos(Q(0)), is_pos(Q(-1))), (False, False), "pos_strict")
  g, rules, dmg = data_checks()
  same(len(dmg), 23, "count")
  for n, r in rules.items(): check(r(g), n)
  for n, (k, obj) in dmg.items(): same(next((j for j, t in rules.items() if not t(obj)), None), k, n)
  for k,v in g.items(): print(k, v)
  print("targeted", len(dmg))

if __name__ == "__main__":
  main()
