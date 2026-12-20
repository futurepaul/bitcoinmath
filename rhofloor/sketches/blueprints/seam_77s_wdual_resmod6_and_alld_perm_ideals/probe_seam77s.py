"""Exact finite diagnostics for Seam 77S (zero floats, zero asserts)."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations as cb, product as pr
from math import comb


def check(cond, msg):
  if not cond:
    raise RuntimeError(msg)


def same(a, b, msg):
  if a != b:
    raise RuntimeError(f"{msg}:{a!r}!={b!r}")


def rkm(rows, p):
  pv = {}
  for raw in rows:
    r = [v % p for v in raw]
    for i, a in enumerate(r):
      if a:
        if i not in pv:
          inv = pow(a, p - 2, p)
          pv[i] = [(inv * x) % p for x in r]
          break
        r[:] = [(x - a * y) % p for x, y in zip(r, pv[i])]
  return len(pv)


def rkq(rows):
  pv = {}
  for raw in rows:
    r = [F(v) for v in raw]
    for i, a in enumerate(r):
      if a != 0:
        if i not in pv:
          inv = F(a.denominator, a.numerator) if a > 0 else F(-a.denominator, -a.numerator)
          pv[i] = [x * inv for x in r]
          break
        r[:] = [x - a * y for x, y in zip(r, pv[i])]
  return len(pv)


def bfs_dist(adj, st, allowed):
  dt, q = {st: 0}, deque([st])
  while q:
    u = q.popleft()
    du = dt[u] + 1
    for v in adj[u]:
      if v in allowed and v not in dt:
        dt[v] = du
        q.append(v)
  return dt


def comp_edges(adj, cut):
  out = []
  for s in sorted(cut):
    seen, q = set(), deque(adj[s])
    while q:
      u = q.popleft()
      if u not in seen:
        seen.add(u)
        if u in cut:
          out.append((s, u))
        else:
          q.extend(adj[u])
  return out


def hall_match(d_reach, hubs, l0):
  match_u = {}
  for h in sorted(hubs):
    for _ in range(l0):
      vis = set()

      def dfs(x):
        for u in sorted(d_reach[x]):
          if u not in vis:
            vis.add(u)
            if u not in match_u or dfs(match_u[u]):
              match_u[u] = x
              return True
        return False

      if not dfs(h):
        return False
  return True


def make_dag():
  adj, nx = {}, [0]

  def add(k=1):
    vs = list(range(nx[0], nx[0] + k))
    nx[0] += k
    for v in vs:
      adj[v] = []
    return vs[0] if k == 1 else vs

  def chn(ln, hd):
    p = [hd]
    for _ in range(ln):
      v = add()
      adj[p[-1]].append(v)
      p.append(v)
    return p

  def fan(rt, d):
    cur = [rt]
    for _ in range(d):
      nxt = []
      for p in cur:
        ab = add(2)
        adj[p].extend(ab)
        nxt.extend(ab)
      cur = nxt
    return cur

  def bmg(cur):
    cur = list(cur)
    while len(cur) > 1:
      nxt = []
      for i in range(0, len(cur), 2):
        if i + 1 == len(cur):
          nxt.append(cur[i])
        else:
          m = add()
          adj[cur[i]].append(m)
          adj[cur[i + 1]].append(m)
          nxt.append(m)
      cur = nxt
    return cur[0]

  return adj, add, chn, fan, bmg


def indeg_max(adj):
  return max(Counter(v for vs in adj.values() for v in vs).values())


def blk_diag(blocks):
  tot, out, off = sum(len(b) for b in blocks), [], 0
  for b in blocks:
    m = len(b)
    for r in b:
      out.append([0] * off + list(r) + [0] * (tot - off - m))
    off += m
  return out


def audit_wdual_port():
  wa0, add0, ch0, fan0, bmg0 = make_dag()
  tu0, uh0, qhs0, qts0 = add0(2), add0(), [], []
  wtp0 = list(tu0)
  for t in tu0:
    wa0[t].append(uh0)
  for u in fan0(ch0(2, uh0)[-1], 2):
    th, qh, ts = add0(2), add0(), add0()
    wtp0.extend([*th, ts])
    for t in th:
      wa0[t].append(qh)
    qp = ch0(3, qh)
    qhs0.append(qh)
    qts0.append(qp[-1])
    wa0[ts].append(qp[2])
    wa0[u].append(qp[-1])
  zm0, wbt0 = bmg0(qts0), add0(2)
  wa0[zm0].extend(wbt0)
  same(indeg_max(wa0), 2, "wd0_idg")
  wtm0, htl0, hhd0 = {*wtp0, *wbt0}, {uh0, *qts0}, {uh0, *qhs0}
  etl0, ehd0 = comp_edges(wa0, {*wtm0, *htl0}), comp_edges(wa0, {*wtm0, *hhd0})
  sig0 = (
      sum(u in htl0 and v in htl0 for u, v in etl0),
      len(etl0),
      sum(u in wtp0 and v in wbt0 for u, v in ehd0),
      len(comp_edges(wa0, {*wtm0, uh0, zm0})),
  )
  same(sig0, (4, 26, 8, 17), "wd0_sig")

  rad = 6
  wa, add, chn, fan, bmg = make_dag()
  tu, uh = add(2), add()
  wtp = list(tu)
  for t in tu:
    wa[t].append(uh)
  q_chains = []
  for u in fan(uh, 2):
    th, qh, ts_up, ts_lo = add(2), add(), add(), add()
    wtp.extend([*th, ts_up, ts_lo])
    for t in th:
      wa[t].append(qh)
    qp = chn(6, qh)
    q_chains.append(qp)
    wa[ts_up].append(qp[1])
    wa[ts_lo].append(qp[4])
    wa[u].append(qp[6])
  zm, wbt = bmg([qp[6] for qp in q_chains]), add(2)
  wa[zm].extend(wbt)
  t_pre, w_suf = add(), add()
  wtp.append(t_pre)
  wbt_ext = [*wbt, w_suf]
  p_pre, p_suf = chn(3, add()), chn(3, add())
  wa[t_pre].append(p_pre[0])
  wa[p_pre[-1]].append(wbt[0])
  wa[q_chains[0][2]].append(p_suf[0])
  wa[p_suf[-1]].append(w_suf)
  same(indeg_max(wa), 2, "wd6_idg")

  wtm, all_nodes = {*wtp, *wbt_ext}, set(wa)
  d_nodes = all_nodes - wtm
  dist_all = {x: bfs_dist(wa, x, all_nodes) for x in all_nodes}
  t_reach_d = {t: bfs_dist(wa, t, {*d_nodes, t}) for t in wtp}
  d_reach_d = {v: set(bfs_dist(wa, v, d_nodes)) for v in d_nodes}
  w_anc = {v: sum(v in t_reach_d[t] for t in wtp) for v in d_nodes}
  w_desc = {v: sum(any(w in wa[u] for u in d_reach_d[v]) for w in wbt_ext) for v in d_nodes}
  for u in d_nodes:
    for v in wa[u]:
      if v in d_nodes:
        check(w_anc[u] <= w_anc[v] and w_desc[u] >= w_desc[v], "mono")
  k_core = {v for v in d_nodes if w_anc[v] >= 2 and w_desc[v] >= 2}
  conv_tr = sum(mid in k_core for u in k_core for w in (d_reach_d[u] & k_core) for mid in d_reach_d[u] if w in d_reach_d[mid])
  all_tr = sum(1 for u in k_core for w in (d_reach_d[u] & k_core) for mid in d_reach_d[u] if w in d_reach_d[mid])
  same((conv_tr, sum(v in k_core for v in [*p_pre, *p_suf])), (all_tr, 0), "k_convex")

  h_tail = {uh, *(qp[6] for qp in q_chains)}
  d_gt1 = {v for v in d_nodes if w_anc[v] >= 2}
  out_gt1 = {*wtm, *(d_nodes - d_gt1)}
  h_din = {v for v in d_gt1 if any(v in wa[x] for x in out_gt1) and len(d_reach_d[v]) >= 3}
  same((len(h_din), hall_match(d_reach_d, h_din, 4)), (13, False), "din_13")
  h_head, h_mid = {uh, *(qp[0] for qp in q_chains)}, {uh, *(qp[3] for qp in q_chains)}
  same((hall_match(d_reach_d, h_head, 4), hall_match(d_reach_d, h_mid, 4), hall_match(d_reach_d, h_mid, 5)), (True, True, False), "mid_hall4")

  def cut_stats(hubs):
    es = comp_edges(wa, {*wtm, *hubs})
    return (
        sum(u in hubs and v in hubs for u, v in es),
        sum(u in wtp and v in wbt and dist_all[u][v] > rad for u, v in es),
        sum(u in hubs and v in wbt and dist_all[u][v] > rad for u, v in es),
    )

  stats = (cut_stats(h_tail), cut_stats(h_head), cut_stats(h_mid))
  same(stats, ((4, 0, 0), (0, 8, 8), (0, 0, 0)), "mid_collapse")
  return (sig0, (len(k_core), len(p_pre) + len(p_suf), len(h_din)), stats)


def audit_wdual_stop():
  inv_l0, tree_cuts = [], ((1,), (2, 3), (4, 5, 3), (2, 6, 7), (4, 5, 6, 7))
  for s in (1, 2, 3):
    k = 3
    adj, add, chn, _, _ = make_dag()
    sink, hd, tl = add(), {}, {}
    for u in range(1, 1 << k):
      cp = chn(s - 1, add())
      hd[u], tl[u] = cp[0], cp[-1]
    adj[tl[1]].append(sink)
    for u in range(2, 1 << k):
      adj[tl[u]].append(hd[u >> 1])
    terms = {sink}
    for lf in range(1 << (k - 1), 1 << k):
      t = add()
      adj[t].append(hd[lf])
      terms.add(t)
    same(indeg_max(adj), 2, "inv_idg")
    d_set = set(adj) - terms
    dr = {v: set(bfs_dist(adj, v, d_set)) for v in d_set}
    dist = {x: bfs_dist(adj, x, set(adj)) for x in adj}
    rad = k * s
    top_cut = {hd[lf] for lf in range(1 << (k - 1), 1 << k)}
    same((hall_match(dr, top_cut, 2 * s - 1), hall_match(dr, top_cut, 2 * s)), (True, False), "inv_hall")
    ratios = tuple(F(len(set().union(*(dr[hd[u]] for u in tc))), len(tc)) for tc in tree_cuts)
    same(ratios, (F(s, 1), F(3 * s, 2), F(5 * s, 3), F(5 * s, 3), F(7 * s, 4)), "frac_ratios")
    es = comp_edges(adj, {*terms, *top_cut})
    same(sum(v == sink and dist[u][v] > rad for u, v in es), 0, "inv_cut_ok")
    inv_l0.append(2 * s - 1)
  same(tuple(inv_l0), (1, 3, 5), "inv_2s1")

  ga, gadd, gchn, _, _ = make_dag()
  gt_top, gt_bot = gadd(), gadd()
  tiers = [gchn(2, gadd()) for _ in range(3)]
  ga[gt_top].append(tiers[2][1])
  ga[tiers[2][2]].append(tiers[1][1])
  ga[tiers[1][2]].append(tiers[0][1])
  ga[tiers[0][2]].append(gt_bot)
  g_terms = {gt_top, gt_bot}
  gd = set(ga) - g_terms
  gdr = {v: set(bfs_dist(ga, v, gd)) for v in gd}
  h_bad = {tiers[0][0], tiers[1][0], tiers[2][0]}
  same(hall_match(gdr, h_bad, 3), True, "stair_bad_hall")
  blocked_cnt = sum(not hall_match(gdr, {*h_bad, v}, 3) for v in gd - h_bad)
  same((blocked_cnt, (gt_top, gt_bot) in comp_edges(ga, {*g_terms, *h_bad})), (len(gd - h_bad), True), "stair_sat")
  h_good = {tiers[0][1], tiers[1][1], tiers[2][1]}
  same((hall_match(gdr, h_good, 2), (gt_top, gt_bot) in comp_edges(ga, {*g_terms, *h_good})), (True, False), "stair_good")

  fano = ((0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2))
  nonstar = sum(all(q in fano[p] for p in a for q in b) for r1 in range(2, 8) for a in cb(range(7), r1) for r2 in range(2, 8) for b in cb(range(7), r2))
  same(nonstar, 0, "fano_k22")
  br = ((0, 1), (1, 2), (2, 0), (1, 3), (3, 0), (1, 4), (4, 0), (1, 5), (5, 0))
  undir_c0, dir_o0 = sum((u == 0) != (v == 0) for u, v in br), sum(u == 0 and v >= 1 for u, v in br)
  same((undir_c0, dir_o0), (5, 1), "thin_bridge")
  return (tuple(inv_l0), (len(gd), len(h_bad), blocked_cnt), (nonstar, len(fano), undir_c0, dir_o0))


def perm_z(mat):
  d, dp = len(mat), {0: 1}
  for col in range(d):
    nx = {}
    for mask, val in dp.items():
      for row in range(d):
        bit = 1 << row
        if not (mask & bit) and mat[row][col]:
          nm = mask + bit
          nx[nm] = nx.get(nm, 0) + val * mat[row][col]
    dp = nx
  return dp.get((1 << d) - 1, 0)


def mk_z(mat, k):
  subs = list(cb(range(len(mat)), k))
  return [[perm_z([[mat[u][i] for i in ii] for u in uu]) for ii in subs] for uu in subs]


def profile_f3_q(mat):
  pf3, pq = [1], [1]
  for k in range(1, len(mat) + 1):
    mk = mk_z(mat, k)
    pf3.append(rkm(mk, 3))
    pq.append(rkq(mk))
  return tuple(pf3), tuple(pq)


def kk_lower_shadow(h, deg, d):
  rem, casc, sh = h, deg, 0
  for a in range(d, -1, -1):
    if casc == 0 or rem == 0:
      break
    c = comb(a, casc)
    if 0 < c <= rem:
      rem -= c
      sh += comb(a, casc - 1)
      casc -= 1
  same(rem, 0, "cascade_exact")
  return sh


def audit_alld_perm():
  h2, m3s = [[1, 1], [1, -1]], [[0, 1, 1], [1, 0, 1], [1, 1, 1]]
  r4, h23, m6s = blk_diag((h2, h2)), blk_diag((h2, h2, h2)), blk_diag((m3s, m3s))
  p_h23_f3, p_h23_q = profile_f3_q(h23)
  p_m6s_f3, p_m6s_q = profile_f3_q(m6s)
  same((p_h23_f3, p_h23_q), ((1, 6, 12, 8, 0, 0, 0), (1, 6, 12, 8, 0, 0, 0)), "h23_prof")
  same((p_m6s_q, p_m6s_f3), ((1, 6, 15, 20, 15, 6, 1), (1, 6, 15, 18, 9, 0, 0)), "m6s_prof")
  for df3, dq in ((p_h23_f3, p_h23_q), (p_m6s_f3, p_m6s_q)):
    for m in range(7):
      check(sum(comb(m - p, p) * df3[m - p] for p in range(m // 2 + 1)) >= comb(6, m), "fib_cat_f3")
      if m >= 1:
        check(sum(comb(m - 1, p) * dq[m - p] for p in range(m)) >= comb(6, m), "sb_cat_q")

  z_floors = []
  for m_blk, b_mat in ((2, r4), (3, h23)):
    d, b2 = 2 * m_blk, [[(x * x) % 3 for x in r] for r in b_mat]
    zf = (d * d - sum(x != 0 for r in b2 for x in r)) - d * (rkm(b2, 3) - 1)
    same(zf, 2 * m_blk * (m_blk - 1), "zf_exact")
    z_floors.append(zf)

  h_seq = (1, 6, 12, 8)
  sh_seq = tuple(kk_lower_shadow(h_seq[j], j, 6) for j in range(1, 4))
  same(sh_seq, (1, 6, 10), "kk_vec")
  for j in range(1, 4):
    check(h_seq[j - 1] >= sh_seq[j - 1], "cl_shadow")

  jumps = tuple(p_m6s_q[k] - p_m6s_f3[k] for k in range(7))
  gf_f3 = tuple(sum((3 if a in (1, 2) else 1) * (3 if b in (1, 2) else 1) for a in range(3) for b in range(3) if a + b == k) for k in range(7))
  same((p_m6s_f3, jumps), (gf_f3, (0, 0, 0, 2, 6, 6, 1)), "snf_vec")
  col_t = (1, -1, 1, 0)
  for xv in pr((-1, 0, 1), repeat=4):
    yv = sum(col_t[a] * xv[a] for a in range(4))
    num = yv ** 3 - sum(col_t[a] * (xv[a] ** 3) for a in range(4))
    same(num % 3, 0, "div3_cube")
    rhs = (
        sum((col_t[a] ** 2) * col_t[c] * (xv[a] ** 2) * xv[c] for a in range(4) for c in range(4) if a != c)
        - sum(col_t[a] * col_t[b] * col_t[c] * xv[a] * xv[b] * xv[c] for a, b, c in cb(range(4), 3))
    )
    same((num // 3 - rhs) % 3, 0, "cube_deriv_mod3")

  gsh = ((1, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, -1))
  r4_nonid = [[sum(r4[i][k] * gsh[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
  same(profile_f3_q(r4_nonid)[0], (1, 4, 5, 4, 0), "p_nonid_4540")

  s4 = [[1, 1, 1, 0], [1, -1, 0, 1], [1, 0, -1, 1], [0, 1, 1, 1]]
  s4_low = [[1, 1, 0, 0], [1, -1, 1, 0], [0, 0, 1, 1], [0, 0, 1, -1]]
  same((rkm(s4, 3), rkm(s4_low, 3)), (4, 4), "s4_inv")
  subs2, eps4 = list(cb(range(4), 2)), [(1,) + e for e in pr((1, -1), repeat=3)]
  dpar4 = [1 if e.count(-1) % 2 == 0 else -1 for e in eps4]
  g_mat = lambda mat: [[me[i] * me[j] for i, j in subs2] for e in eps4 for me in ([sum(mat[a][m] * e[a] for a in range(4)) for m in range(4)],)]
  gr, gs = g_mat(r4), g_mat(s4)
  b2_nz_f3 = 0
  for ii, i_pair in enumerate(subs2):
    for jj, j_pair in enumerate(subs2):
      pz = perm_z([[r4[a][m] for m in i_pair] + [s4[a][n] for n in j_pair] for a in range(4)])
      gsum = sum(dpar4[ei] * gr[ei][ii] * gs[ei][jj] for ei in range(8))
      gsum3 = sum((dpar4[ei] * gr[ei][ii] * gs[ei][jj]) % 3 for ei in range(8)) % 3
      same((F(gsum, 8), (gsum3 * 2 - pz) % 3), (F(pz, 1), 0), "glynn_qf3")
      b2_nz_f3 += int(pz % 3 != 0)
  rep_sq2 = lambda mat: rkm([[(2 * mat[a][m] * mat[b][m]) % 3 for a, b in subs2] for m in range(4)], 3)
  dr_r4, dr_s4l = rep_sq2(r4), rep_sq2(s4_low)
  b2_low_f3 = sum(perm_z([[r4[a][m] for m in ip] + [s4_low[a][n] for n in jp] for a in range(4)]) % 3 != 0 for ip in subs2 for jp in subs2)
  same((dr_r4, dr_s4l, b2_low_f3, b2_nz_f3), (2, 3, 6, 22), "defect_exact")
  return (p_h23_f3, tuple(z_floors), jumps, (dr_r4, dr_s4l, b2_low_f3, b2_nz_f3))


def walsh_l1(n, fn):
  h = [1 - 2 * fn(x) for x in pr((0, 1), repeat=n)]
  for sh in range(n):
    step = 1 << sh
    for i in range(0, 1 << n, step * 2):
      for j in range(i, i + step):
        a, b = h[j], h[j + step]
        h[j], h[j + step] = a + b, a - b
  return F(sum(abs(v) for v in h), 1 << n)


def geq_free_xor(x, y):
  b = 1
  for xi, yi in zip(reversed(x), reversed(y)):
    b = yi ^ ((xi ^ yi ^ 1) & (b ^ yi))
  return b


def audit_mod6_stop():
  k, n = 3, 8
  u8 = [[int(i <= j) for j in range(n)] for i in range(n)]
  for i in range(n):
    xb = tuple((i >> (k - 1 - r)) & 1 for r in range(k))
    for j in range(n):
      yb = tuple((j >> (k - 1 - r)) & 1 for r in range(k))
      same(geq_free_xor(xb, yb), u8[i][j], "geq3_ckt")
  flats = [[(x, y) for x in pr((0, 1), repeat=k) for y in pr((0, 1), repeat=k) if all(x[r] == y[r] for r in range(t)) and (t == k or x[t] != y[t])] for t in range(k + 1)]
  same((len(flats), sum(len(fl) for fl in flats)), (4, 64), "flats_part")
  for t, fl in enumerate(flats):
    for x, y in fl:
      same(geq_free_xor(x, y), 1 if t == k else y[t], "flat_aff")
  l1_geq3, rk2_u8, rk3_u8 = walsh_l1(6, lambda z: geq_free_xor(z[:3], z[3:])), rkm(u8, 2), rkm(u8, 3)
  same((k, len(flats), l1_geq3, rk2_u8, rk3_u8), (3, 4, F(4, 1), 8, 8), "u8_gap")

  l1_m6, l1_m3 = walsh_l1(6, lambda x: int(sum(x) % 6 == 0)), walsh_l1(6, lambda x: int(sum(x) % 3 == 0))
  l1_gad = tuple(walsh_l1(3 * m, lambda x, m=m: sum(((x[3 * i] + x[3 * i + 1] + x[3 * i + 2]) % 3) % 2 for i in range(m)) % 2) for m in (1, 2, 3))
  ip3_fn = lambda z: sum(z[i] & z[3 + i] for i in range(3)) % 2
  same((sum(ip3_fn(z) for z in pr((0, 1), repeat=6)), l1_m6, l1_m3, l1_gad, walsh_l1(6, ip3_fn)), (28, F(23, 8), F(37, 8), (F(5, 2), F(25, 4), F(125, 8)), F(8, 1)), "mod6_l1")
  return ((k, len(flats), l1_geq3, rk2_u8, rk3_u8), (l1_m6, l1_m3, l1_gad, walsh_l1(6, ip3_fn)))


def evidence():
  return {"wdual_port": audit_wdual_port(), "wdual_stop": audit_wdual_stop(), "alld_perm": audit_alld_perm(), "mod6_stop": audit_mod6_stop()}


EXP = {
    "wdual_port": ((4, 26, 8, 17), (38, 8, 13), ((4, 0, 0), (0, 8, 8), (0, 0, 0))),
    "wdual_stop": ((1, 3, 5), (9, 3, 6), (0, 7, 5, 1)),
    "alld_perm": ((1, 6, 12, 8, 0, 0, 0), (4, 12), (0, 0, 0, 2, 6, 6, 1), (2, 3, 6, 22)),
    "mod6_stop": ((3, 4, F(4, 1), 8, 8), (F(23, 8), F(37, 8), (F(5, 2), F(25, 4), F(125, 8)), F(8, 1))),
}


def negative_controls(w):
  specs = (
      ("bad_wd0", "wdual_replay", "wdual_port", 0, (0, 26, 8, 17)),
      ("bad_core", "convex_core", "wdual_port", 1, (46, 0, 13)),
      ("bad_mid", "midpoint_collapse", "wdual_port", 2, ((4, 0, 0), (0, 8, 8), (4, 0, 0))),
      ("bad_inv", "invtree_kraft", "wdual_stop", 0, (2, 4, 6)),
      ("bad_stair", "stair_trap", "wdual_stop", 1, (9, 3, 0)),
      ("bad_fano", "biclique_thintree", "wdual_stop", 2, (1, 6, 5, 5)),
      ("bad_cat", "catalecticant_h23", "alld_perm", 0, (1, 6, 12, 7, 0, 0, 0)),
      ("bad_syz", "syzygy_floor", "alld_perm", 1, (3, 11)),
      ("bad_snf", "smith_3jump", "alld_perm", 2, (0, 0, 0, 0, 0, 0, 0)),
      ("bad_glynn", "glynn_defect", "alld_perm", 3, (3, 3, 0, 22)),
      ("bad_u8", "u8_pivot_gap", "mod6_stop", 0, (3, 4, F(4, 1), 4, 4)),
      ("bad_m6l1", "mod6_walsh_blowup", "mod6_stop", 1, (F(1, 1), F(1, 1), (F(1, 1), F(1, 1), F(1, 1)), F(8, 1))),
  )
  corrupt = {}
  for lbl, ob, key, idx, val in specs:
    row = list(w[key])
    row[idx] = val
    corrupt[lbl] = (ob, {**w, key: tuple(row)})
  return corrupt


def data_checks():
  w = evidence()
  obligations = {
      "wdual_replay": lambda z: z["wdual_port"][0] == EXP["wdual_port"][0],
      "convex_core": lambda z: z["wdual_port"][1] == EXP["wdual_port"][1],
      "midpoint_collapse": lambda z: z["wdual_port"][2] == EXP["wdual_port"][2],
      "invtree_kraft": lambda z: z["wdual_stop"][0] == EXP["wdual_stop"][0],
      "stair_trap": lambda z: z["wdual_stop"][1] == EXP["wdual_stop"][1],
      "biclique_thintree": lambda z: z["wdual_stop"][2] == EXP["wdual_stop"][2],
      "catalecticant_h23": lambda z: z["alld_perm"][0] == EXP["alld_perm"][0],
      "syzygy_floor": lambda z: z["alld_perm"][1] == EXP["alld_perm"][1],
      "smith_3jump": lambda z: z["alld_perm"][2] == EXP["alld_perm"][2],
      "glynn_defect": lambda z: z["alld_perm"][3] == EXP["alld_perm"][3],
      "u8_pivot_gap": lambda z: z["mod6_stop"][0] == EXP["mod6_stop"][0],
      "mod6_walsh_blowup": lambda z: z["mod6_stop"][1] == EXP["mod6_stop"][1],
  }
  corrupt = negative_controls(w)
  same(len(corrupt), 12, "corrupt_cnt")
  return w, obligations, corrupt


def main():
  w, obligations, corrupt = data_checks()
  for name, fn in obligations.items():
    check(fn(w), name)
  for exp, cand in corrupt.values():
    same(next((name for name, fn in obligations.items() if not fn(cand)), None), exp, "damage")
  for k in ("wdual_port", "wdual_stop", "alld_perm", "mod6_stop"):
    print(k, w[k])
  print("targeted", len(corrupt))


if __name__ == "__main__":
  main()
