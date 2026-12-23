#!/usr/bin/env python3
"""Standalone exact integer/rational verification probe for 94N v2 (Loops 1-6)."""

from copy import deepcopy
from fractions import Fraction as F
from math import comb, factorial, isqrt
import sys


def fdiv(a, b):
  fa, fb = F(a), F(b)
  if fb == 0:
    raise ZeroDivisionError("fdiv by zero")
  return F(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def padd(p, q):
  return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0)) for i in range(max(len(p), len(q)))]


def peval(p, x):
  a = F(0)
  for c in reversed(p):
    a = a * x + c
  return a


def pcomp_lin(p, a0, a1):
  res, pw = [F(0)], [F(1)]
  for c in p:
    res = padd(res, [c * x for x in pw])
    nx = [F(0)] * (len(pw) + 1)
    for i, v in enumerate(pw):
      nx[i] += v * a0
      nx[i + 1] += v * a1
    pw = nx
  return res


def pdiv_lin(p, r):
  q, rem = [], F(0)
  for c in reversed(p):
    rem = c - rem * r
    q.append(rem)
  rem = q.pop()
  return list(reversed(q)), rem


def cheb_polys(n):
  ps = [[F(1)], [F(0), F(1)]]
  for _ in range(2, n + 1):
    ps.append(padd([F(0)] + [2 * c for c in ps[-1]], [-c for c in ps[-2]]))
  return ps[: n + 1]


def periodic_g(P, sc):
  h, tab = P // 2, [F(0)] * P
  for w in range(-h + 1, h + 1):
    if w in (0, 1):
      v = F(1, 2) if w == 0 else F(-1, 2)
    else:
      rt = F(isqrt(w * (w - 1) * sc * sc), sc)
      v = (rt if w > 1 else -rt) - (w - F(1, 2))
    tab[w % P] = v
  return tab


def rk(rows):
  M = [[F(x) for x in r] for r in rows]
  m, n, r = len(M), len(M[0]), 0
  for c in range(n):
    p = next((i for i in range(r, m) if M[i][c] != 0), -1)
    if p < 0:
      continue
    M[r], M[p] = M[p], M[r]
    pv = M[r][c]
    for i in range(r + 1, m):
      if M[i][c] != 0:
        fac = fdiv(M[i][c], pv)
        for j in range(c, n):
          M[i][j] -= fac * M[r][j]
    r += 1
  return r


def u_mat(h, M):
  n = 1 << h
  return [[F(0) if i == j else F(M ** (2 * (i ^ j).bit_length() + (1 if i < j else 0))) for j in range(n)] for i in range(n)]


def u2_exact(sM):
  M = sM * sM
  us = [[F(sM**5), F(sM**3), F(0)], [F(sM**5), F(0), F(M)], [F(0), F(M * M), F(M * M)], [F(0), F(M * M), F(-M * M)]]
  bs = [([F(0), F(0), F(1)], F(0)), ([F(0), F(1), F(0)], F(0))]
  for s, r in [(-1, F(1, 2 * M)), (1, F(1, 2 * sM))]:
    a = fdiv(-(sM**3 + s * M) * r, 2 * sM**5)
    t = fdiv((sM**3 - s * M) * r, 2 * sM**5)
    bs.append(([a, r, s * r], 1 - t * t))
  return us, bs


def ms_step(rows, cols, af, bf):
  med = sorted(af(x) for x in rows)[(len(rows) - 1) // 2]
  clt = [y for y in cols if bf(y) < med]
  return ([x for x in rows if af(x) >= med], clt) if len(clt) * 2 >= len(cols) else ([x for x in rows if af(x) <= med], [y for y in cols if bf(y) >= med])


def eval_3cmp(sc, x, y):
  a, b = sc
  c0, c1, c2 = a[0][x] > b[0][y], a[1][x] > b[1][y], a[2][x] > b[2][y]
  return (c0 and c1) or ((not c1) and c2)


def sub_tree(tr, root):
  out, st = {}, [root]
  while st:
    u = st.pop()
    out[u] = list(tr[u])
    st.extend(tr[u])
  return out


def leaf_cnt(tr, root):
  cnt, ord_, st = {}, [], [root]
  while st:
    u = st.pop()
    ord_.append(u)
    st.extend(tr[u])
  for u in reversed(ord_):
    cnt[u] = 1 if not tr[u] else sum(cnt[c] for c in tr[u])
  return cnt


def active_cen(tr, root):
  cnt = leaf_cnt(tr, root)
  tot, u = cnt[root], root
  while tr[u]:
    hv = [c for c in tr[u] if 3 * cnt[c] > 2 * tot]
    if not hv:
      return max(tr[u], key=lambda c: cnt[c])
    u = hv[0]
  return u


def prune_contract(tr, root, drop):
  par = {c: u for u, ks in tr.items() for c in ks}
  p = par[drop]
  sib = [c for c in tr[p] if c != drop][0]
  nt = deepcopy(tr)
  if p == root:
    return sub_tree(nt, sib), sib
  gp = par[p]
  nt[gp] = [sib if c == p else c for c in nt[gp]]
  return sub_tree(nt, root), root


def pareto_chains(pts):
  idx = sorted(enumerate(pts), key=lambda kv: (kv[1][0], kv[1][1]))
  dp = []
  for i, (_, (_, b2)) in enumerate(idx):
    dp.append(1 + max((dp[j] for j in range(i) if idx[j][1][1] > b2), default=0))
  ch = [[] for _ in range(max(dp))]
  for item, cid in zip(idx, dp):
    ch[cid - 1].append(item)
  return ch


def build_witness():
  al = [[(c * x + o) % 16 for x in range(16)] for c, o in [(3, 5), (7, 2), (5, 11)]]
  bl = [[(c * y + o) % 16 for y in range(16)] for c, o in [(11, 1), (5, 9), (3, 4)]]
  rr, rc = list(range(16)), list(range(16))
  for i in range(3):
    rr, rc = ms_step(rr, rc, lambda x, t=al[i]: t[x], lambda y, t=bl[i]: t[y])
  lt = {0: [1, 2], 1: [3, 4], 2: [5, 6], 3: [7, 8], 4: [9, 10], 5: [11, 12], 6: []}
  nxt = 13
  for u in range(7, 19):
    lt[u], lt[nxt], lt[nxt + 1] = [nxt, nxt + 1], [], []
    nxt += 2
  sh, bs = 25, [10**13, 2 * 10**13, 4 * 10**13]
  u2_u, u2_b = u2_exact(10)
  ppts = [(1, 3), (1, 5), (2, 2), (2, 4), (3, 1), (3, 3), (4, 2), (5, 1)]
  return dict(
      c_deg=8, c_ps=cheb_polys(8), p_R=9, p_e=F(1, 20),
      q_P=16, q_e=F(1, 2), q_g=periodic_g(16, 10000), tw=[3, 5, 7, 11],
      c1B=16, c1N=35,
      apts=[[F(1, 2), F(-3, 4), F(2), F(1, 3)], [F(-1, 5), F(1), F(0), F(7, 3)], [F(3, 2), F(1, 4), F(-1, 2), F(-2, 3)]],
      lps=[2, 3, 4, 5, 6], lrs=[F(1, 5), F(1, 2), F(1), F(3, 2), F(3)], lrt={p: F(p - 2, p - 1) for p in range(2, 7)},
      tb=[F(2, 13), F(5, 13), F(6, 13)],
      pM=[[(i - j) * (i - j - 1) for j in range(1, 7)] for i in range(1, 7)], pe=F(1, 20),
      sM=10, u2u=u2_u, u2b=u2_b, u3M=100, pth=[F(1), F(3), F(7, 2), F(11)],
      mp=(20, 4, F(1, 16), 16), xp8=[(0, 1), (2, 3), (4, 5)], msc=(al, bl), mrc=(rr, rc),
      l5n=[2, 10, 100, 10000], l5t=lt, l5c=active_cen(lt, 0),
      l6K=13400001, l6s=sh, l6b=bs, l6q=[(b + 2) // (160000 * (1 << sh)) for b in bs],
      ppt=ppts, pch=pareto_chains(ppts),
  )


def ob1_cheb_pole(w):
  ps, j, R, eps = w["c_ps"], w["c_deg"], w["p_R"], w["p_e"]
  if len(ps) != j + 1 or R <= 1 or ps[0] != [1] or ps[1] != [0, 1] or any(ps[k] != padd([F(0)] + [2 * c for c in ps[k - 1]], [-c for c in ps[k - 2]]) for k in range(2, j + 1)):
    return False
  Tj, a0, a1 = ps[j], F(R + 1, R - 1), F(-2, R - 1)
  Tj_x = pcomp_lin(Tj, a0, a1)
  for t in [F(0), F(1, 2), F(1), F(2), F(5)]:
    t2 = t * t
    den = peval(Tj, a0 - a1 * t2)
    qr, rem = pdiv_lin(padd([den], [-c for c in Tj_x]), t2)
    if den < fdiv(3, eps) or rem != 0 or len(qr) > j:
      return False
    qt = [fdiv(c, den) for c in qr]
    if any(abs(1 - (xv + t2) * peval(qt, xv)) * 3 > eps or abs(peval(qt, xv)) * (1 + t2) > 2 for xv in [1, 2, 5, R]):
      return False
  if (1 - fdiv(eps, 3)) ** 2 < 1 - eps or (1 + fdiv(eps, 3)) ** 2 > 1 + eps or any(sum(comb(d + t - 1, t) for t in range(1, j + 1)) != comb(d + j, j) - 1 or comb(d + j, j) - 1 >= (d + 1) ** j for d in [1, 2, 5]):
    return False
  u1 = [0, 1, 0, 1, 0, 1, 0, 0, 1, 1]
  cuts, ms = [u1, u1[-1:] + u1[:-1]], [[(2 * k, 2 * k + 1) for k in range(5)], [(2 * k + 1, (2 * k + 2) % 10) for k in range(5)]]
  sl = [[sum(u[a] != u[b] for a, b in m) - 1 for m in ms] for u in cuts]
  return all(sum(u) % 2 == 1 for u in cuts) and sl == [[2, 4], [4, 2]] and rk(sl) == 2

def ob2_quad_sos(w):
  P, eps, g = w["q_P"], w["q_e"], w["q_g"]
  if P % 2 != 0 or P < fdiv(8, eps) or len(g) != P or any(v < F(-1, 2) or v > F(1, 2) for v in g):
    return False
  for x in range(-24, 26):
    M, Tsq = x * (x - 1), (x - F(1, 2) + g[x % P]) ** 2
    if (x in (0, 1) and Tsq != 0) or (x not in (0, 1) and abs(Tsq - M) * 4 > eps * M):
      return False
  M_ce = [[(2 - (3 if i == j else 0)) * (1 - (3 if i == j else 0)) for j in range(5)] for i in range(5)]
  T_ce = [[1 - (2 if i == j else 0) for j in range(5)] for i in range(5)]
  wts = w["tw"]
  if rk(M_ce) != 1 or rk(T_ce) != 5 or F(3, 2) - F(1, 2) != 1 or F(3, 2) * 5 - F(1, 2) * 5 <= 1 or len(wts) != 4 or min(wts) <= 0:
    return False
  cm, inc, chg, tot = min(wts), [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)], [-1, 1, 1, 1], F(0)
  for msk in range(64):
    b = [1 if ((msk >> e) & 1) else -1 for e in range(6)]
    cs = [F(1 - chg[v] * b[inc[v][0]] * b[inc[v][1]] * b[inc[v][2]], 2) for v in range(4)]
    lhs = sum(wts[v] * cs[v] for v in range(4)) - cm
    if lhs != cm * (sum(cs) - 1) + sum((wts[v] - cm) * cs[v] * cs[v] for v in range(4)) or lhs < 0:
      return False
    tot += lhs
  if tot != 32 * sum(wts) - 64 * cm:
    return False
  edp2, ep2, edph, edmh = F(0), F(0), F(0), F(0)
  for msk in range(16):
    xs = [1 if ((msk >> i) & 1) else -1 for i in range(4)]
    Z = xs[0] * xs[1] * xs[2] * xs[3]
    D, pv = 1 - 2 * Z, 1 + 2 * xs[0] - xs[1] + 3 * xs[2] - xs[3]
    edp2, ep2 = edp2 + D * pv * pv, ep2 + pv * pv
    hc = 32 * F(1 + Z, 2) + sum(F(1 - x, 2) for x in xs) - 1
    edph, edmh = (edph + D * hc, edmh) if D > 0 else (edph, edmh - D * hc)
  return edp2 == ep2 and fdiv(F(3, 2) * edph - F(1, 2) * edmh, 16) == -6


def ob3_weierstrass_lp(w):
  B, Nt = w["c1B"], w["c1N"]
  tms = [(-1 if k % 2 else 1) * F(2 * B ** (2 * k + 1), (2 * k + 1) * factorial(2 * k + 2)) for k in range(Nt + 1)]
  if not (sum(tms) > 3 and sum(tms[:-1]) + F(4, B) < F(7, 2)):
    return False
  pts, tv = w["apts"], [F(2), F(-1), F(3), F(1, 2), F(-1, 3)]
  for p in pts:
    d = len(p) + 1
    A = [[sum(c * c for c in p) if i == 0 == j else (-p[j - 1] if i == 0 else (-p[i - 1] if j == 0 else (1 if i == j else 0))) for j in range(d)] for i in range(d)]
    if any(sum(v[i] * A[i][j] * v[j] for i in range(d) for j in range(d)) != sum((v[0] * p[k] - v[k + 1]) ** 2 for k in range(len(p))) for v in [[F(1)] + list(q) for q in pts] + [tv]):
      return False
  if any(-((j - 6) * (j - 1)) != abs(j - 6) * abs(j - 1) for j in range(1, 7)):
    return False
  gale = sum(1 for m in range(256) if format(m, "08b").count("1") == 4 and (lambda s: all(len(r) % 2 == 0 for r in (s[s.index("0"):] + s[:s.index("0")]).split("0")))(format(m, "08b")))
  ek, vs = F(1, 5), F(1, 100)
  el = 1 + vs + fdiv(vs * vs, 2) + fdiv(vs**3, 6)
  if gale != comb(6, 2) + comb(5, 1) or (1 + fdiv(ek, 12)) ** 6 > 1 + ek or (1 - fdiv(ek, 12)) ** 6 < 1 - ek:
    return False
  if not (el + fdiv(vs**4, 12) - vs - 1 < fdiv(el, 2) and el - vs - 1 >= fdiv(vs**3, 6) and fdiv(sum(F(4**k, factorial(k)) for k in range(8)), 2) >= 5):
    return False
  for p in w["lps"]:
    rt = w["lrt"][p]
    if rt != F(p - 2, p - 1) or any((r ** (2 * p) - p * r * r + p - 1) != (r**p - 1) ** 2 + 2 * (r**p - F(p, 2) * r * r + F(p, 2) - 1) or 2 * (r**p - F(p, 2) * r * r + F(p, 2) - 1) < 0 or 2 * (r**p - F(p, 2) * r * r + F(p, 2) - 1) > rt * (r ** (2 * p) - p * r * r + p - 1) for r in w["lrs"]):
      return False
  if any(u**3 - F(3, 2) * u * u + F(1, 2) != F(1, 2) * u**3 * (fdiv(1, u) ** 3 - 3 * fdiv(1, u) + 2) for u in [F(1, 2), F(2, 3), F(1), F(3, 2), F(2)]):
    return False
  for ml in (2, 3):
    pl = 1 << ml
    for xv in [F(1, 2), F(1), F(3, 2), F(2)]:
      phi = [F(1)] + [xv ** (1 << k) for k in range(ml)]
      for tv_ in [F(1, 3), F(1), F(2)]:
        if sum((1 << (j - 1)) * tv_ ** (pl - 2 * (1 << (ml - j))) * (phi[ml - j + 1] - tv_ ** (1 << (ml - j)) * phi[0]) ** 2 for j in range(1, ml + 1)) != xv**pl - pl * tv_ ** (pl - 1) * xv + (pl - 1) * tv_**pl:
          return False
  return True


def ob4_tri_exceed(w):
  vs, pa, br = [(F(1), F(0)), (F(4, 5), F(3, 5)), (F(1), F(1, 3))], (F(12, 13), F(5, 13)), w["tb"]
  if len(br) != 3 or any(c < 0 for c in br) or sum(br) != 1 or (sum(br[k] * vs[k][0] for k in range(3)), sum(br[k] * vs[k][1] for k in range(3))) != pa:
    return False
  for ux, uy in [(F(0), F(1)), (F(-3, 5), F(4, 5)), (F(-1), F(0)), (F(0), F(-1)), (F(4, 5), F(-3, 5))]:
    mu = fdiv(uy, F(3, 5))
    sl = [1 - (ux * vx + uy * vy) for vx, vy in vs]
    if (ux - F(4, 5) * mu > 0 and mu > 0) or any(s < 0 for s in sl) or sum(br[k] * sl[k] for k in range(3)) != 1 - (ux * pa[0] + uy * pa[1]):
      return False
  M, eps = w["pM"], w["pe"]
  if len(M) != 6 or any(len(r) != 6 for r in M) or rk(M) != 3:
    return False
  sub = [[M[i][j] for j in range(1, 5)] for i in range(1, 5)]
  perms = [(a, b, c, 6 - a - b - c) for a in range(4) for b in range(4) if b != a for c in range(4) if c not in (a, b)]
  if sorted([p for p in [sub[0][q[0]] * sub[1][q[1]] * sub[2][q[2]] * sub[3][q[3]] for q in perms] if p], reverse=True) != [144, 96, 48]:
    return False
  a, b = (1 - eps) ** 2, (1 + eps) ** 2
  s6l, s6h, s3l, s3h = F(2449, 1000), F(2450, 1000), F(1732, 1000), F(17321, 10000)
  if b * 12 > F(1323, 100) or a * 12 < F(1083, 100) or s6l**2 >= 6 or s6h**2 <= 6 or s3l**2 >= 3 or s3h**2 <= 3:
    return False
  return a * 4 * (s6l + s3l) > F(1509, 100) > b * 12 and b * 4 * s6h - a * 4 * s3l < F(456, 100) < a * 12 and b * 4 * s3h < F(764, 100) < a * 12


def ob5_bregman_u2_u3(w):
  for xs, fs, gs in [([0, 3, 11], [2, -5, 7], [-1, 4, 13]), ([F(-7, 2), F(1, 3), F(5, 4)], [9, F(1, 2), F(-3, 5)], [F(2, 7), -11, F(3, 2)])]:
    S = [[fs[i] - fs[j] - gs[j] * (xs[i] - xs[j]) for j in range(3)] for i in range(3)]
    if (S[0][2] - S[0][1] - S[1][2]) * (S[2][0] - S[2][1] - S[1][0]) != (S[0][1] + S[1][0]) * (S[1][2] + S[2][1]):
      return False
  Mo, eo, sM = 64, F(1, 64), w["sM"]
  if (2 * eo * Mo**5 + (1 + eo) * Mo**3) * (2 * eo * Mo**4 + (1 + eo) * Mo**2) >= (1 - eo) ** 2 * (Mo**3 + Mo**2) * (Mo**5 + Mo**4) or sM * sM <= fdiv(F(11, 10), F(9, 10)) ** 3:
    return False
  for smv, uv, bv in [(sM, w["u2u"], w["u2b"]), (1, *u2_exact(1))]:
    U2 = u_mat(2, smv * smv)
    if len(uv) != 4 or len(bv) != 4 or any(bj < 0 for _, bj in bv) or any(sum(uv[i][k] * bv[j][0][k] for k in range(3)) ** 2 + bv[j][1] * uv[i][0] ** 2 != U2[i][j] for i in range(4) for j in range(4)):
      return False
  M3 = w["u3M"]
  U3 = u_mat(3, M3)
  for i in range(8):
    for j in range(8):
      acc = sum(M3 ** (2 * l + 1) * ((1 - ((i >> (l - 1)) & 1)) * ((j >> (l - 1)) & 1)) + M3 ** (2 * l) * (((i >> (l - 1)) & 1) * (1 - ((j >> (l - 1)) & 1))) for l in range(1, 4))
      t = U3[i][j]
      if (i == j and acc != 0) or (i != j and (acc < (1 - F(2, M3)) * t or acc > (1 + F(2, M3)) * t)):
        return False
  t1, t3, t4, t5 = w["pth"]
  sM3 = isqrt(M3)
  return (t4 - t3) * (t5 - t1) + (t3 - t1) * (t5 - t4) == (t4 - t1) * (t5 - t3) and sM3 * sM3 == M3 and F(2, sM3) + F(2, sM3 * M3) < 1


def ob6_menu_xor_ms(w):
  n, k, dlt, Lr = w["mp"]
  sL, di = isqrt(Lr), fdiv(1, dlt)
  if sL * sL != Lr or k * 2 >= n or F(2, sL) ** k > dlt or Lr**n < 4**n * di**4 or F(3, 5) * Lr**n <= di or F(3 // 2, 3) >= F(1, 2):
    return False
  for Lx, prs in [(4, [(0, 1), (2, 3)]), (8, w["xp8"])]:
    used = [i for pr in prs for i in pr]
    if len(prs) * 2 > Lx or len(set(used)) != len(used) or any(i < 0 or i >= Lx for i in used):
      return False
    ec = (1 << (Lx - 1)) // Lx
    for pos in range(Lx):
      for val in (0, 1):
        cnt = [0] * Lx
        for arr in range(1 << Lx):
          if ((arr >> pos) & 1) == val:
            cnt[sum((((arr >> a) ^ (arr >> b)) & 1) << bi for bi, (a, b) in enumerate(prs))] += 1
        if any(c != ec for c in cnt):
          return False
  lr, lc = [(5 * x + 3) % 16 for x in range(16)], [(7 * y + 1) % 16 for y in range(16)]
  rh, ch = [x for x in range(16) if lr[x] <= 7], [y for y in range(16) if lc[y] - F(1, 2) >= 7]
  if len(rh) < 8 or len(ch) < 8 or any(lr[x] == lc[y] for x in rh for y in ch):
    return False
  er, ecc = ms_step(list(range(16)), list(range(16)), lambda x: F(lr[x]), lambda y: lc[y] - F(1, 2))
  er, ecc = ms_step(er, ecc, lambda x: F(-lr[x]), lambda y: -lc[y] - F(1, 2))
  if len(er) < 4 or len(ecc) < 4 or any((lr[x] == lc[y]) != (lr[er[0]] == lc[ecc[0]]) for x in er for y in ecc):
    return False
  sc, (sr, scc) = w["msc"], w["mrc"]
  return len(sr) >= 2 and len(scc) >= 2 and all(eval_3cmp(sc, x, y) == eval_3cmp(sc, sr[0], scc[0]) for x in sr for y in scc)


def ob7_exp_proj_leaf(w):
  ehi = F(272, 100)
  qe = fdiv(16 * ehi * ehi, 1 << 14)
  if qe >= 1 or fdiv(qe, 1 - qe) >= F(8, 1000) or (48 * 1000 // 10000) * 67 >= 1000 or sum(1 << lv for lv in range(1, 5)) != 30 or (7 - 3 + 1) * 3 <= 14 or sum(comb(8, s) * F(factorial(s), 4 * 16**s) for s in range(1, 9)) >= F(1, 4):
    return False
  for npv in w["l5n"]:
    t = npv**9
    b = t.bit_length()
    lg = 48 + (b - 1 if (1 << (b - 1)) >= t else b)
    if (1 << lg) <= (4800 * ehi**3 * npv**4 * lg) ** 2:
      return False
  tr, cen = w["l5t"], w["l5c"]
  cnt = leaf_cnt(tr, 0)
  if cen not in cnt or not (cnt[0] <= 3 * cnt[cen] <= 2 * cnt[0]):
    return False
  ct, cr, rnd, s0 = deepcopy(tr), 0, 0, cnt[0]
  while True:
    cc = leaf_cnt(ct, cr)
    s = cc[cr]
    if s == 1:
      break
    wn = active_cen(ct, cr)
    sw = cc[wn]
    if not (s <= 3 * sw <= 2 * s):
      return False
    ct, cr = (sub_tree(ct, wn), wn) if sw >= s - sw else prune_contract(ct, cr, wn)
    rnd += 1
  return F(3, 2) ** rnd <= s0


def ob8_split_pareto(w):
  lk, sh, bs, qs = w["l6K"], w["l6s"], w["l6b"], w["l6q"]
  ci = 1 << sh
  if lk <= 670 * 20000 or ci < 20000 or 3 + lk + sh > ci or len(bs) != len(qs) or len(qs) < 3 or sum(comb(12, i) * F(2, 864) ** i for i in range(3, 13)) > 2 * F(1, 12) ** 3:
    return False
  cK = F(1, ci)
  if any(qv < 1 or (i > 0 and qv <= qs[i - 1]) or 2 * qv * (F(80000, b + 2) + F(1, 10**20)) > cK for i, (b, qv) in enumerate(zip(bs, qs))):
    return False
  pts, chs = w["ppt"], w["pch"]
  if sorted(o for ch in chs for o, _ in ch) != list(range(len(pts))) or any(ch[i][1][0] > ch[i + 1][1][0] or ch[i][1][1] > ch[i + 1][1][1] for ch in chs for i in range(len(ch) - 1)):
    return False
  return all({o for cid, ch in enumerate(chs) for pos, (o, _) in enumerate(ch) if sum(a1 > b1 and a2 > b2 for _, (b1, b2) in ch) > pos} == {i for i, (b1, b2) in enumerate(pts) if a1 > b1 and a2 > b2} for a1 in range(7) for a2 in range(7))


def build_obligations():
  return dict(ob1_cheb_pole=ob1_cheb_pole, ob2_quad_sos=ob2_quad_sos, ob3_weierstrass_lp=ob3_weierstrass_lp, ob4_tri_exceed=ob4_tri_exceed, ob5_bregman_u2_u3=ob5_bregman_u2_u3, ob6_menu_xor_ms=ob6_menu_xor_ms, ob7_exp_proj_leaf=ob7_exp_proj_leaf, ob8_split_pareto=ob8_split_pareto)

def mutations(base):
  ms = {}
  specs = [
      ("mut_cheb_pole", "ob1_cheb_pole", lambda m: m["c_ps"][8].__setitem__(8, m["c_ps"][8][8] + F(1, 3))),
      ("mut_quad_zero", "ob2_quad_sos", lambda m: m["q_g"].__setitem__(0, F(1, 4))),
      ("mut_c1_limit", "ob3_weierstrass_lp", lambda m: m.__setitem__("c1B", 2)),
      ("mut_lp_rate", "ob3_weierstrass_lp", lambda m: m["lrt"].__setitem__(4, F(1, 2))),
      ("mut_tri_bary", "ob4_tri_exceed", lambda m: m["tb"].__setitem__(0, m["tb"][0] + F(1, 10))),
      ("mut_para_eps", "ob4_tri_exceed", lambda m: m.__setitem__("pe", F(1, 5))),
      ("mut_u2_exact_b", "ob5_bregman_u2_u3", lambda m: m["u2b"].__setitem__(2, (m["u2b"][2][0], F(-1, 10)))),
      ("mut_xor_pairs", "ob6_menu_xor_ms", lambda m: m.__setitem__("xp8", [(0, 1), (1, 2), (2, 3)])),
      ("mut_active_cen", "ob7_exp_proj_leaf", lambda m: m.__setitem__("l5c", 0)),
      ("mut_l6_q_budget", "ob8_split_pareto", lambda m: m["l6q"].__setitem__(0, m["l6q"][0] + 1)),
      ("mut_pareto_ord", "ob8_split_pareto", lambda m: m["pch"].__setitem__(0, list(reversed(m["pch"][0])))),
  ]
  for name, tgt, fn in specs:
    m = deepcopy(base)
    fn(m)
    ms[name] = (tgt, m)
  m8 = deepcopy(base)
  br, bc = m8["mrc"]
  cand = next((x for x in range(16) if any(eval_3cmp(m8["msc"], x, y) != eval_3cmp(m8["msc"], br[0], bc[0]) for y in bc)), -1)
  br.append(cand) if cand >= 0 else br.clear()
  ms["mut_ms_rect"] = ("ob6_menu_xor_ms", m8)
  return ms

def data_checks():
  w = build_witness()
  return w, build_obligations(), mutations(w)

def main():
  w, obs = build_witness(), build_obligations()
  for name, fn in obs.items():
    if fn(w) is not True:
      raise RuntimeError("failed obligation: " + name)
  tc = sum(eval_3cmp(w["msc"], x, y) for x in range(16) for y in range(16))
  print("94N_V2_OK", f"obs={len(obs)}", f"pole_R={w['p_R']}", f"deg={w['c_deg']}", f"quad_P={w['q_P']}", f"u2_M={w['sM'] ** 2}", f"cen={w['l5c']}", f"chains={len(w['pch'])}", f"ms_true={tc}", f"qs={w['l6q']}")
  return 0


if __name__ == "__main__":
  sys.exit(main())
