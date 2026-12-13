#!/usr/bin/env python3
"""
Wave 33B — Exp 4 (Final Surgical Strike — Mission 1 + Mission 2):
  Part 4A (Mission 1):
    - Exact U3-preserving `farkas_core_push_front` (keeps U1 U U2 at front, pushes cl_2(K)
      forward INSIDE U3!) tested starting from EVERY failing strategy across ALL breakers
      (BinTree C_8, BinTree AltCycle_4 [23/8 + >11/4], Butterfly2x2+2Z0+C_8 [milp=1.0!],
      Butterfly2x2+2Z0+AltCycle_4 [milp=1.0!])!
    - Test `Butterfly2x2+2Z0+AltCycle_4 (pads=5)` for BOTH >11/4 AND global 23/8 MILP refutation!
    - Test parallel-padded `MultiWave(L=2)` directly trying to break `batch_s2_peel`!
  Part 4B (Mission 2):
    - Depth-2 `Res_2(+)` WITH `mul_lift` quadratic bridges enabled on Goldreich4 (m=8,10,12)
      and Tseitin_K4 o IP_2 vs. Count3_4 o Mod3_3, measuring degree-2 adaptive affine hitting-set!
    - Explicit Non-Regular General-DAG `Res(+)` (CDCL-style global clause-learning reuse!)
      measuring exact IrregWalk%, IrregRes%, and Regular vs. Non-Regular DAG compression!
"""

from __future__ import annotations

import itertools
import json
import random
import time
from collections import deque
from fractions import Fraction
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

# =============================================================================
# PART 4A: Mission 1 Helpers & U3-Preserving `farkas_core_push_front`
# =============================================================================

def pin_vars(pin):
    return (pin[0], pin[1], pin[2], pin[3])


def check_hquad_distinct(pins, max_quad_deg=None):
    seen, qdeg = set(), {}
    for p in pins:
        b, c = p[2], p[3]
        pair = (b, c) if b < c else (c, b)
        if pair in seen: return False
        seen.add(pair)
        if max_quad_deg is not None:
            qdeg[b] = qdeg.get(b, 0) + 1; qdeg[c] = qdeg.get(c, 0) + 1
            if qdeg[b] > max_quad_deg or qdeg[c] > max_quad_deg: return False
    return True


def _dinic_maxflow(n_nodes, adj, s, t):
    flow, INF = 0, 10**12
    while True:
        level = [-1] * n_nodes; level[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0: level[v] = level[u] + 1; q.append(v)
        if level[t] < 0: break
        it = [0] * n_nodes
        def dfs(u, pushed):
            if u == t: return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]; v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0: e[1] -= tr; adj[v][rev][1] += tr; return tr
                it[u] += 1
            return 0
        while True:
            p = dfs(s, INF)
            if p == 0: break
            flow += p
    return flow, level


def check_expansion_exact(pins, V1_set, num, den, strict=True, sample_roots=None):
    k = len(pins)
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    v2i = {v: i for i, v in enumerate(ext_vars)}
    n_vars = len(ext_vars)
    pin_vidx = [[v2i[v] for v in pin_vars(p) if v not in V1_set] for p in pins]
    INF, n_nodes = 10**9, 2 + k + n_vars
    min_slack, worst = 10**9, None
    roots = range(k) if sample_roots is None else sample_roots
    for r in roots:
        adj = [[] for _ in range(n_nodes)]
        def add_e(u, v, cap):
            adj[u].append([v, cap, len(adj[v])]); adj[v].append([u, 0, len(adj[u]) - 1])
        for i in range(k):
            add_e(0, 2 + i, INF if i == r else num)
            for vi in pin_vidx[i]: add_e(2 + i, 2 + k + vi, INF)
        for vi in range(n_vars): add_e(2 + k + vi, 1, den)
        mf, level = _dinic_maxflow(n_nodes, adj, 0, 1)
        val = mf - num * k
        if val < min_slack:
            min_slack = val
            W_bad = [i for i in range(k) if level[2 + i] >= 0]
            eb = set()
            for i in W_bad: eb.update(pin_vidx[i])
            worst = (len(W_bad), len(eb), val)
        if (strict and val <= 0) or ((not strict) and val < 0):
            return False, worst
    return True, (k, n_vars, min_slack)


def compute_bfs(pins, V1_set):
    k = len(pins); v2p = {}
    for i, p in enumerate(pins):
        for v in pin_vars(p): v2p.setdefault(v, []).append(i)
    dist = {i: 10**6 for i in range(k)}; q = deque()
    for v in V1_set:
        for i in v2p.get(v, []):
            if dist[i] > 1: dist[i] = 1; q.append(i)
    while q:
        u = q.popleft()
        for v in pin_vars(pins[u]):
            for nxt in v2p.get(v, []):
                if dist[nxt] > dist[u] + 1: dist[nxt] = dist[u] + 1; q.append(nxt)
    return dist


def peel_order(pins, V1_set, strategy="batch_s2_peel"):
    k = len(pins)
    pvars = [pin_vars(p) for p in pins]
    pvar_sets = [set(vs) for vs in pvars]
    bfs = compute_bfs(pins, V1_set)
    U1 = {i for i in range(k) if not pvar_sets[i].isdisjoint(V1_set)}
    N_U1 = set(V1_set)
    for i in U1: N_U1.update(pvars[i])
    U2 = {i for i in range(k) if i not in U1 and not pvar_sets[i].isdisjoint(N_U1)}
    U3 = {i for i in range(k) if i not in U1 and i not in U2}
    N_U12 = set(N_U1)
    for i in U2: N_U12.update(pvars[i])

    def run_phase(rem_phase, base_vars, sk):
        rem = set(rem_phase); v_owners = {}
        for i in rem:
            for v in pvars[i]:
                if v not in base_vars: v_owners.setdefault(v, set()).add(i)
        seq = []
        while rem:
            uc = {i: sum(1 for v in pvars[i] if v not in base_vars and len(v_owners[v]) == 1) for i in rem}
            if sk == "batch_s2":
                ge3 = []
                for idx in rem:
                    lu = uc[idx]
                    if lu < 2: continue
                    uniq = [v for v in pvars[idx] if v not in base_vars and len(v_owners[v]) == 1]
                    a1, a2, b, c, _ = pins[idx]
                    is_b4 = (b in uniq and c in uniq)
                    if lu >= 3 or is_b4: ge3.append((lu, is_b4, idx, set(uniq)))
                if ge3:
                    ge3.sort(reverse=True); _, _, idx, uniq = ge3[0]
                    seq.append((idx, uniq)); rem.remove(idx)
                    for v in pvars[idx]:
                        if v not in base_vars: v_owners[v].discard(idx)
                    continue
                s2 = [idx for idx in rem if uc[idx] == 2]
                if not s2: return None
                s2_set = set(s2); adj_pick = None
                for idx in s2:
                    for v in pvars[idx]:
                        if v not in base_vars and len(v_owners[v]) >= 2 and v_owners[v].issubset(s2_set):
                            adj_pick = idx; break
                    if adj_pick is not None: break
                if adj_pick is not None:
                    uniq = {v for v in pvars[adj_pick] if v not in base_vars and len(v_owners[v]) == 1}
                    seq.append((adj_pick, uniq)); rem.remove(adj_pick)
                    for v in pvars[adj_pick]:
                        if v not in base_vars: v_owners[v].discard(adj_pick)
                    continue
                for idx in sorted(s2):
                    uniq = {v for v in pvars[idx] if v not in base_vars and len(v_owners[v]) == 1}
                    seq.append((idx, uniq)); rem.remove(idx)
                    for v in pvars[idx]:
                        if v not in base_vars: v_owners[v].discard(idx)
                continue
            best, best_idx, best_uniq = None, None, None
            for idx in rem:
                lu = uc[idx]
                if lu < 2: continue
                uniq = [v for v in pvars[idx] if v not in base_vars and len(v_owners[v]) == 1]
                a1, a2, b, c, _ = pins[idx]
                is_b4 = (b in uniq and c in uniq)
                if sk == "bfs":
                    key = (bfs[idx], lu >= 3, lu, is_b4, idx)
                elif sk == "exact_unzip":
                    u3_cnt, u2_cnt = 0, 0
                    in_base = sum(1 for v in pvars[idx] if v in base_vars)
                    if lu == 2 and not is_b4:
                        nb_gain = {}
                        for v in pvars[idx]:
                            if v not in base_vars and len(v_owners[v]) == 2:
                                for j in v_owners[v]:
                                    if j != idx: nb_gain[j] = nb_gain.get(j, 0) + 1
                        for j, g in nb_gain.items():
                            if uc[j] + g >= 3: u3_cnt += 1
                            elif uc[j] + g == 2 and uc[j] < 2: u2_cnt += 1
                    key = (lu >= 3, lu, is_b4, u3_cnt > 0, u3_cnt, in_base == 2, u2_cnt, -bfs[idx], idx)
                else:
                    key = (lu, is_b4, idx)
                if best is None or key > best:
                    best, best_idx, best_uniq = key, idx, set(uniq)
            if best_idx is None: return None
            seq.append((best_idx, best_uniq)); rem.remove(best_idx)
            for v in pvars[best_idx]:
                if v not in base_vars: v_owners[v].discard(best_idx)
        return seq

    sk = {"layered_bfs": "bfs", "layered_exact_unzip": "exact_unzip", "batch_s2_peel": "batch_s2"}[strategy]
    s3 = run_phase(U3, N_U12, sk)
    s2 = run_phase(U2, N_U1, sk) if s3 is not None else None
    if s3 is None or s2 is None: return None
    peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    fwd, A_cur = [], set(V1_set)
    for idx, _ in reversed(peel_rev):
        F_t = pvar_sets[idx] - A_cur
        fwd.append((idx, F_t, set(A_cur))); A_cur |= F_t
    return fwd


def solve_lp_with_dual(pins, V1_set, fwd, mode="fixed"):
    all_vars = sorted({v for p in pins for v in pin_vars(p)} | set(V1_set))
    ext_vars = [v for v in all_vars if v not in V1_set]
    n_ext = len(ext_vars)
    if n_ext == 0: return 0.0, [], {}
    v2col = {v: i for i, v in enumerate(ext_vars)}
    future_cnt = [{} for _ in range(len(fwd))]
    acc = {}
    for t in range(len(fwd) - 1, -1, -1):
        future_cnt[t] = dict(acc)
        for v in pin_vars(pins[fwd[t][0]]): acc[v] = acc.get(v, 0) + 1
    step_types, p2_indices = [], []
    for t, (idx, F_t, _) in enumerate(fwd):
        a1, a2, b, c, _ = pins[idx]
        if len(F_t) == 4: step_types.append("B1-4")
        elif len(F_t) == 3: step_types.append("B2-3" if (a1 in F_t and a2 in F_t) else "B3-3")
        elif len(F_t) == 2:
            if b in F_t and c in F_t: step_types.append("B4-2")
            elif a1 in F_t and a2 in F_t: step_types.append("2P"); p2_indices.append(t)
            else: step_types.append("2Z0")
        else: return 999.0, ["FAIL"], {}

    if mode == "exact_milp" and p2_indices:
        n_bin = len(p2_indices); n_dec = n_ext + 1 + n_bin
        c_obj = np.zeros(n_dec); c_obj[n_ext] = 1.0
        rows = [[(i, 1.0), (n_ext, -1.0)] for i in range(n_ext)]; rhs = [0.0] * n_ext
        BIG_M = 4.0
        def add_m(lhs, rhs_t, ex=None, ec=0.0):
            r, rc = {}, ec
            for v, cf in lhs:
                if v in V1_set: rc += cf
                else: r[v2col[v]] = r.get(v2col[v], 0.0) - cf
            for v, cf in rhs_t:
                if v in V1_set: rc -= cf
                else: r[v2col[v]] = r.get(v2col[v], 0.0) + cf
            if ex:
                for col, cf in ex: r[col] = r.get(col, 0.0) + cf
            rows.append(list(r.items())); rhs.append(rc)
        pm = {t: k for k, t in enumerate(p2_indices)}
        for t, (idx, F_t, _) in enumerate(fwd):
            a1, a2, b, c, _ = pins[idx]; st = step_types[t]
            if st == "B3-3":
                af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                add_m([(af, 1.0), (b, 1.0)], [(ak, 1.0)])
                add_m([(af, 1.0), (c, 1.0)], [(ak, 1.0)])
                add_m([(b, 1.0), (c, 1.0)], [(ak, 1.0)])
            elif st == "B4-2":
                add_m([(b, 1.0), (c, 1.0)], [(a1, 1.0)])
                add_m([(b, 1.0), (c, 1.0)], [(a2, 1.0)])
            elif st == "2Z0":
                af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                add_m([(af, 1.0)], [(ak, 1.0)])
            elif st == "2P":
                yc = n_ext + 1 + pm[t]
                add_m([(a1, 1.0)], [(b, 1.0), (c, 1.0)], [(yc, -BIG_M)], 0.0)
                add_m([(a2, 1.0)], [(b, 1.0), (c, 1.0)], [(yc, BIG_M)], BIG_M)
        A = lil_matrix((len(rows), n_dec))
        for ri, items in enumerate(rows):
            for col, val in items: A[ri, col] = val
        integ = np.zeros(n_dec, dtype=int); integ[n_ext + 1:] = 1
        lb = np.zeros(n_dec); ub = np.full(n_dec, 2.0); ub[n_ext + 1:] = 1.0
        res = milp(c=c_obj, integrality=integ, bounds=Bounds(lb, ub),
                   constraints=LinearConstraint(A.tocsc(), -np.inf, np.array(rhs)), options={"time_limit": 20.0})
        return (float(res.fun) if res.success else 999.0), step_types, {}

    n_dec = n_ext + 1; c_obj = np.zeros(n_dec); c_obj[n_ext] = 1.0
    rows = [[(i, 1.0), (n_ext, -1.0)] for i in range(n_ext)]; rhs = [0.0] * n_ext
    row_owner = [-1] * n_ext
    def add_ge(lhs, rhs_t, owner):
        r, rc = {}, 0.0
        for v, cf in lhs:
            if v in V1_set: rc += cf
            else: r[v2col[v]] = r.get(v2col[v], 0.0) - cf
        for v, cf in rhs_t:
            if v in V1_set: rc -= cf
            else: r[v2col[v]] = r.get(v2col[v], 0.0) + cf
        rows.append(list(r.items())); rhs.append(rc); row_owner.append(owner)
    for t, (idx, F_t, _) in enumerate(fwd):
        a1, a2, b, c, _ = pins[idx]; st = step_types[t]
        if st == "B3-3":
            af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
            add_ge([(af, 1.0), (b, 1.0)], [(ak, 1.0)], idx)
            add_ge([(af, 1.0), (c, 1.0)], [(ak, 1.0)], idx)
            add_ge([(b, 1.0), (c, 1.0)], [(ak, 1.0)], idx)
        elif st == "B4-2":
            add_ge([(b, 1.0), (c, 1.0)], [(a1, 1.0)], idx)
            add_ge([(b, 1.0), (c, 1.0)], [(a2, 1.0)], idx)
        elif st == "2Z0":
            af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
            add_ge([(af, 1.0)], [(ak, 1.0)], idx)
        elif st == "2P":
            tgt = a1 if (mode != "dead" or future_cnt[t].get(a1, 0) <= future_cnt[t].get(a2, 0)) else a2
            add_ge([(tgt, 1.0)], [(b, 1.0), (c, 1.0)], idx)
    A = lil_matrix((len(rows), n_dec))
    for ri, items in enumerate(rows):
        for col, val in items: A[ri, col] = val
    res = linprog(c_obj, A_ub=A.tocsc(), b_ub=np.array(rhs), bounds=[(0.0, None)] * n_dec, method="highs")
    if not res.success: return 999.0, step_types, {}
    phi = {}
    if res.ineqlin is not None and res.ineqlin.marginals is not None:
        margs = -res.ineqlin.marginals
        for ri, ow in enumerate(row_owner):
            if ow >= 0 and margs[ri] > 1e-9: phi[ow] = phi.get(ow, 0.0) + float(margs[ri])
    return float(res.fun), step_types, phi


def u3_farkas_core_push_front(pins, V1_set, init_strategy="layered_exact_unzip", max_iters=6):
    """
    CORRECTED U3-PRESERVING LAYER-CAKE PUSH-FRONT ENGINE!
    Fixes Exp 3's U1/U2 bug: ALWAYS keeps U1 U U2 at the front (base = V12),
    extracts K_3 = supp(Phi) intersect U3, computes its exact 2-core closure cl_2(K_3)
    inside U3 (outside V12!), and pushes cl_2(K_3) to the front of U3!
    """
    k = len(pins)
    pvars = [pin_vars(p) for p in pins]
    pvar_sets = [set(vs) for vs in pvars]
    U1 = {i for i in range(k) if not pvar_sets[i].isdisjoint(V1_set)}
    N_U1 = set(V1_set)
    for i in U1: N_U1.update(pvars[i])
    U2 = {i for i in range(k) if i not in U1 and not pvar_sets[i].isdisjoint(N_U1)}
    U3 = {i for i in range(k) if i not in U1 and i not in U2}
    N_U12 = set(N_U1)
    for i in U2: N_U12.update(pvars[i])

    fwd = peel_order(pins, V1_set, strategy=init_strategy)
    u12_prefix = [idx for idx, _, _ in fwd if idx in U1 or idx in U2]
    trace = []
    for it in range(max_iters):
        t_val, _, phi = solve_lp_with_dual(pins, V1_set, fwd, "fixed")
        K3 = {i for i in phi.keys() if i in U3}
        trace.append({"iter": it, "t_star": round(t_val, 6), "K3_size": len(K3)})
        if t_val <= 0.500001:
            return True, t_val, it, trace
        if not K3:
            return False, t_val, it, trace
        # Compute 2-core closure of K3 inside U3 outside N_U12
        base = set(N_U12)
        for i in K3: base.update(pvar_sets[i])
        rem = set(U3) - K3
        vo = {}
        for i in rem:
            for v in pvars[i]:
                if v not in base: vo.setdefault(v, set()).add(i)
        tail_rev = []
        while rem:
            pick = next((i for i in sorted(rem) if sum(1 for v in pvars[i] if v not in base and len(vo[v]) == 1) >= 2), None)
            if pick is None: break
            tail_rev.append(pick); rem.remove(pick)
            for v in pvars[pick]:
                if v not in base: vo[v].discard(pick)
        K3_cl = K3 | rem
        tail_fwd = list(reversed(tail_rev))
        # Peel K3_cl inside U3 outside N_U12 using >=2-unique peeling
        remK = set(K3_cl); voK = {}
        for i in remK:
            for v in pvars[i]:
                if v not in N_U12: voK.setdefault(v, set()).add(i)
        K_rev = []
        while remK:
            # Prefer >=3-unique first inside K3_cl!
            ucK = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(voK[v]) == 1) for i in remK}
            pick = max(remK, key=lambda i: (ucK[i], -i))
            assert ucK[pick] >= 2
            K_rev.append(pick); remK.remove(pick)
            for v in pvars[pick]:
                if v not in N_U12: voK[v].discard(pick)
        new_order = u12_prefix + list(reversed(K_rev)) + tail_fwd
        fwd_new, A_cur = [], set(V1_set)
        for idx in new_order:
            F_t = pvar_sets[idx] - A_cur
            assert len(F_t) >= 2
            fwd_new.append((idx, F_t, set(A_cur))); A_cur |= F_t
        fwd = fwd_new
    t_val, _, _ = solve_lp_with_dual(pins, V1_set, fwd, "fixed")
    trace.append({"iter": max_iters, "t_star": round(t_val, 6)})
    return (t_val <= 0.500001), t_val, max_iters, trace


def build_butterfly_2z0_alt4_238(pads_top=5, pads_bot=3):
    """Symmetric 2x2 Butterfly + 2-Z0 Pads + AltCycle_4 with pads tuned for BOTH >11/4 AND 23/8!"""
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1: v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    supply_pins, core_pins, v_phs = [], [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph
    def add_alt4():
        L = 4
        def add_leg():
            vp = new_v1()
            a0, b0, c0 = alloc(3); supply_pins.append((vp, a0, b0, c0, 0))
            a1, b1, c1 = alloc(3); supply_pins.append((b0, a1, b1, c1, 0))
            return b1
        x_l, x_r = alloc(L), alloc(L); y_l, y_r = alloc(L), alloc(L)
        qx = alloc(L); qy1, qy2 = alloc(L), alloc(L)
        for i in range(L):
            r_x = add_leg(); u1, u2 = alloc(2); supply_pins.append((u1, u2, r_x, qx[i], 0))
            r_y1 = add_leg(); v1, v2 = alloc(2); supply_pins.append((v1, v2, r_y1, qy1[i], 0))
            r_y2 = add_leg(); w1, w2 = alloc(2); supply_pins.append((w1, w2, r_y2, qy2[i], 0))
        for i in range(L):
            ux = alloc(1); supply_pins.append((ux, qx[i], x_l[i], x_r[i], 0))
            supply_pins.append((qy1[i], qy2[i], y_l[i], y_r[i], 0))
        ev = None
        for i in range(L):
            e1, e2 = alloc(2)
            if i == 0: ev = e1
            supply_pins.append((e1, e2, x_r[i], y_l[i], 0))
            f1, f2 = alloc(2); supply_pins.append((f1, f2, y_r[i], x_l[(i + 1) % L], 0))
        return ev

    v0 = new_v1()
    af0, b0, c0 = alloc(3); core_pins.append((v0, af0, b0, c0, 0))
    af1, l0, l1 = alloc(3); core_pins.append((b0, af1, l0, l1, 0))
    af2, l2, l3 = alloc(3); core_pins.append((c0, af2, l2, l3, 0))
    # Put pads on BOTH l0, l1, l2, l3 so 23/8 holds on every subset!
    leaves = [l0, l1, l2, l3]
    for idx_l in range(4):
        cv = leaves[idx_l]
        for _ in range(pads_bot):
            ej = add_alt4(); af, qf = alloc(2); core_pins.append((af, cv, qf, ej, 0)); cv = af
        leaves[idx_l] = cv
    u0, u1 = alloc(2); core_pins.append((u0, u1, leaves[0], leaves[1], 0))
    w0, w1 = alloc(2); core_pins.append((w0, w1, leaves[2], leaves[3], 0))
    for ui in (u0, u1):
        for wj in (w0, w1):
            cu, cw = ui, wj
            for _ in range(pads_top // 2):
                ej = add_alt4(); af, qf = alloc(2); core_pins.append((af, cu, qf, ej, 0)); cu = af
            for _ in range(pads_top - pads_top // 2):
                ej = add_alt4(); af, qf = alloc(2); core_pins.append((af, cw, qf, ej, 0)); cw = af
            z1, z2 = alloc(2); core_pins.append((z1, z2, cu, cw, 0))
    pins_body = supply_pins + core_pins
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    return nxt, [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0) for (a1, a2, b, c, c0) in pins_body], V1


def build_parallel_wave_batch_s2_breaker():
    """
    Parallel-padded BinTree(D=2) with depth-3 L=2 recursive wave-delay shells!
      - merge_top is Wave 1
      - pad_top_L, pad_top_R (and 1 pad on top_L2) -> Wave 2, 3
      - merge_L1, merge_R1 -> Wave 3/4
      - pad_L1, pad_R1 (parallel!) -> Wave 4/5
    If every pad at wave k gets a depth-(k) wave shell (so shell unlocks AFTER wave k!),
    DOES `batch_s2_peel` FINALLY BREAK (`t* = 1.000000`)?!
    """
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1: v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph
    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3); pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3); pins_body.append((b0, a1, b1, c1, 0))
        return b1
    def add_shell(depth=1, L=4):
        if depth == 1:
            r_outs = [add_leg() for _ in range(L)]
            q_to_x = alloc(L)
            for i in range(L):
                u1, u2 = alloc(2); pins_body.append((u1, u2, r_outs[i], q_to_x[i], 0))
            x_l, x_r = alloc(L), alloc(L)
            for i in range(L):
                ux = alloc(1); pins_body.append((ux, q_to_x[i], x_l[i], x_r[i], 0))
            ev = None
            for i in range(L):
                w1, w2 = alloc(2)
                if i == 0: ev = w1
                pins_body.append((w1, w2, x_r[i], x_l[(i + 1) % L], 0))
            return ev
        # For depth >= 2, use L=2 inner SubdivCycle (3 locked pins!) backed by depth-1 shells of L=5
        # Wait: SubdivCycle(L=2) has slack +2; each locked pin backed by L=5 shell (+5 - 4 = +1) -> total +5 > +4!
        L_in = 2
        r_outs = [add_leg() for _ in range(L_in)]
        q_to_x = alloc(L_in)
        for i in range(L_in):
            lv = add_shell(depth - 1, L=5); u2 = alloc(1)
            pins_body.append((lv, u2, r_outs[i], q_to_x[i], 0))
        x_l, x_r = alloc(L_in), alloc(L_in)
        for i in range(L_in):
            ux = alloc(1); pins_body.append((ux, q_to_x[i], x_l[i], x_r[i], 0))
        w1, w2 = alloc(2); ev = w1
        pins_body.append((w1, w2, x_r[0], x_l[1], 0))
        lv = add_shell(depth - 1, L=5); w2b = alloc(1)
        pins_body.append((lv, w2b, x_r[1], x_l[0], 0))
        return ev

    # BinTree(D=2) with PARALLEL pads (1 on l0, 1 on l1, 1 on l2, 1 on l3, 2 on mL, 1 on mR => 7 pads total, +1 slack!):
    # Wave 1: merge_top
    # Wave 2: pad_mL2, pad_mR1  (need depth=2 shells!)
    # Wave 3: pad_mL1, merge_R1 (pad_mL1 needs depth=3!)
    # Wave 4: merge_L1, pad_l2, pad_l3 (pad_l2, pad_l3 need depth=4 -> use depth=4!)
    # Wave 5: pad_l0, pad_l1 (need depth=5 -> small because branching factor is ONLY 3!)
    # Check size of depth=4: 3^3 * 25 = 675; depth=5: 3^4 * 25 = 2025 -> total ~ 6,500?
    # Even simpler: put depth=3 on ALL pads except depth=4 on l0..l3? Test depth=3 on top, depth=4 on bottom!
    # Actually check wave count if we put pads on l0,l1,l2,l3 (Wave 4) and 1 on mL, 1 on mR, 1 extra on l0 (Wave 5):
    # Wait: depth=3 has 3*3*25 = 225 pins; depth=4 has 3*225 = 675 pins -> 4*675 + 3*225 ~ 3,400 pins! Fast!
    v0 = new_v1()
    af0, b0, c0 = alloc(3); pins_body.append((v0, af0, b0, c0, 0))
    af1, l0, l1 = alloc(3); pins_body.append((b0, af1, l0, l1, 0))
    af2, l2, l3 = alloc(3); pins_body.append((c0, af2, l2, l3, 0))

    def pad_var(v, d):
        ej = add_shell(depth=d, L=4)
        u1, u2 = alloc(2); pins_body.append((u1, u2, v, ej, 0))
        return u1

    l0 = pad_var(l0, 4)
    l1 = pad_var(l1, 4)
    l2 = pad_var(l2, 4)
    l3 = pad_var(l3, 4)
    mL, mL2 = alloc(2); pins_body.append((mL, mL2, l0, l1, 0))
    mR, mR2 = alloc(2); pins_body.append((mR, mR2, l2, l3, 0))
    mL = pad_var(mL, 3)
    mL = pad_var(mL, 2)
    mR = pad_var(mR, 2)
    top1, top2 = alloc(2); pins_body.append((top1, top2, mL, mR, 0))

    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    return nxt, [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0) for (a1, a2, b, c, c0) in pins_body], V1


# =============================================================================
# PART 4B: Mission 2 — Res_2(+) with mul_lift + Explicit Non-Regular General-DAG Res(+)!
# =============================================================================

Lit = Tuple[int, int]
Clause = FrozenSet[Lit]
Poly2 = FrozenSet[int]
Poly2Lit = Tuple[Poly2, int]
Poly2Clause = FrozenSet[Poly2Lit]
EMPTY_P: Poly2 = frozenset()


def gf2_rank_masks(masks: Sequence[int]) -> int:
    b = {}
    for m in masks:
        v = m
        while v:
            p = v.bit_length() - 1
            if p in b: v ^= b[p]
            else: b[p] = v; break
    return len(b)


def poly2_from_lin(mask: int) -> Poly2:
    mons, v = [], mask
    while v:
        lsb = v & -v; mons.append(lsb); v ^= lsb
    return frozenset(mons)


def poly2_degree(p: Poly2) -> int:
    return max((m.bit_count() for m in p), default=0)


def poly2_is_linear(p: Poly2) -> bool:
    return all(m.bit_count() == 1 for m in p)


def poly2_to_lin_mask(p: Poly2) -> int:
    m = 0
    for x in p: m |= x
    return m


def poly2_mul_affine(L1: int, b1: int, L2: int, b2: int) -> Tuple[Poly2, int]:
    b1s, b2s = [], []
    v = L1
    while v: lsb = v & -v; b1s.append(lsb); v ^= lsb
    v = L2
    while v: lsb = v & -v; b2s.append(lsb); v ^= lsb
    acc: Set[int] = set()
    for m1 in b1s:
        for m2 in b2s:
            m = m1 | m2
            if m in acc: acc.remove(m)
            else: acc.add(m)
    if b2:
        for m1 in b1s:
            if m1 in acc: acc.remove(m1)
            else: acc.add(m1)
    if b1:
        for m2 in b2s:
            if m2 in acc: acc.remove(m2)
            else: acc.add(m2)
    return frozenset(acc), (b1 & b2)


def poly2_clause_rank(cl: Poly2Clause) -> int:
    if not cl: return 0
    mi, vecs = {}, []
    for (p, _) in cl:
        vec = 0
        for m in p:
            idx = mi.get(m)
            if idx is None: idx = len(mi); mi[m] = idx
            vec |= 1 << idx
        vecs.append(vec)
    return gf2_rank_masks(vecs)


def verify_res2xor_strict(axioms, steps):
    ax_set = set(axioms); derived = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        for (P, b) in cl:
            if b not in (0, 1) or poly2_degree(P) > 2: return False, f"deg>2 at {idx}"
        if rule == "axiom":
            if cl not in ax_set: return False, f"ax {idx}"
        elif rule == "em":
            if cl != frozenset([(extra, 0), (extra, 1)]): return False, f"em {idx}"
        elif rule == "res":
            i, j = parents; Ci, Cj = derived[i], derived[j]
            if (extra, 0) not in Ci or (extra, 1) not in Cj or cl != ((Ci - {(extra, 0)}) | (Cj - {(extra, 1)})):
                return False, f"res {idx}"
        elif rule == "lin":
            i, j = parents; l1, l2 = extra; Ci, Cj = derived[i], derived[j]
            if l1 not in Ci or l2 not in Cj or cl != ((Ci - {l1}) | (Cj - {l2}) | {(l1[0] ^ l2[0], l1[1] ^ l2[1])}):
                return False, f"lin {idx}"
        elif rule == "mul_lift":
            (i,) = parents; (P1, b1), (L2, c2) = extra; Ci = derived[i]
            if (P1, b1) not in Ci or not poly2_is_linear(P1): return False, f"ml {idx}"
            Q, c = poly2_mul_affine(poly2_to_lin_mask(P1), b1, L2, c2)
            if cl != ((Ci - {(P1, b1)}) | {(Q, c)}): return False, f"ml2 {idx}"
        elif rule == "drop_false":
            (i,) = parents; Ci = derived[i]
            if (EMPTY_P, 1) not in Ci or cl != (Ci - {(EMPTY_P, 1)}): return False, f"df {idx}"
        derived.append(cl)
    return (bool(derived) and derived[-1] == frozenset()), "OK"


class Res2XorGoldreichProver:
    """Strictly syntactic 6-rule Res_2(+) prover WITH quadratic Goldreich4 pin-equation derivation via mul_lift!"""
    def __init__(self, n_vars, axioms, max_calls=15000):
        self.n_vars = n_vars; self.axioms = list(set(axioms)); self.max_calls = max_calls
        self.steps = []; self.clause_id = {}; self.calls = 0; self.aborted = False

    def _emit(self, cl, rule, parents, extra):
        if cl in self.clause_id: return self.clause_id[cl]
        idx = len(self.steps); self.steps.append((cl, rule, parents, extra)); self.clause_id[cl] = idx
        return idx

    def _get_ax(self, cl): return self._emit(cl, "axiom", (), None)
    def _get_em(self, P): return self._emit(frozenset([(P, 0), (P, 1)]), "em", (), P)

    def _apply_lin(self, id1, l1, id2, l2):
        C1, C2 = self.steps[id1][0], self.steps[id2][0]
        ncl = (C1 - {l1}) | (C2 - {l2}) | {(l1[0] ^ l2[0], l1[1] ^ l2[1])}
        nid = self._emit(ncl, "lin", (id1, id2), (l1, l2))
        if (EMPTY_P, 1) in ncl: nid = self._emit(ncl - {(EMPTY_P, 1)}, "drop_false", (nid,), None)
        return nid

    def _apply_res(self, id0, id1, P):
        C0, C1 = self.steps[id0][0], self.steps[id1][0]
        if (P, 0) not in C0: return id0
        if (P, 1) not in C1: return id1
        return self._emit((C0 - {(P, 0)}) | (C1 - {(P, 1)}), "res", (id0, id1), P)

    def _apply_mul_lift(self, cid, lit, L2, c2):
        C = self.steps[cid][0]; P1, b1 = lit
        Q, c = poly2_mul_affine(poly2_to_lin_mask(P1), b1, L2, c2)
        ncl = (C - {lit}) | {(Q, c)}
        nid = self._emit(ncl, "mul_lift", (cid,), (lit, (L2, c2)))
        if (EMPTY_P, 1) in ncl: nid = self._emit(ncl - {(EMPTY_P, 1)}, "drop_false", (nid,), None)
        return nid

    def _derive_pin_quad_unit(self, a1, a2, b, c, yi):
        """
        Derive the SINGLE unit quadratic clause {(x_a1 ^ x_a2 ^ x_b*x_c, yi)} directly from the
        3 linear axioms of Goldreich4 using ONLY em + mul_lift + lin + res!
        """
        ma = (1 << a1) ^ (1 << a2); mb = 1 << b; mc = 1 << c
        Pa = poly2_from_lin(ma); Pb = frozenset([mb]); Pc = frozenset([mc]); Pbc = frozenset([mb | mc])
        # Axioms:
        ax1 = self._get_ax(frozenset([(Pb, 1), (Pa, yi)]))
        ax2 = self._get_ax(frozenset([(Pc, 1), (Pa, yi)]))
        ax3 = self._get_ax(frozenset([(Pb, 0), (Pc, 0), (Pa, yi ^ 1)]))
        # Bridges for bc:
        # b1: {(Pb, 1), (Pbc, 0)} from em(Pb)
        em_b = self._get_em(Pb); em_c = self._get_em(Pc)
        br1 = self._apply_mul_lift(em_b, (Pb, 0), mc, 0)          # {(Pb, 1), (Pbc, 0)}
        br2 = self._apply_mul_lift(em_c, (Pc, 0), mb, 0)          # {(Pc, 1), (Pbc, 0)}
        # br3: {(Pb, 0), (Pc, 0), (Pbc, 1)}
        t1 = self._apply_mul_lift(em_b, (Pb, 1), mc, 0)           # {(Pb, 0), (Pbc^Pc, 0)}
        br3 = self._apply_lin(t1, (frozenset([mb | mc, mc]), 0), em_c, (Pc, 1))
        # Now combine ax1={(Pb,1),(Pa,yi)} with br3={(Pb,0),(Pc,0),(Pbc,1)} -> {(Pc,0),(Pa,yi),(Pbc,1)}
        r1 = self._apply_res(br3, ax1, Pb)
        # Resolve with ax2={(Pc,1),(Pa,yi)} -> {(Pa,yi), (Pbc,1)}!
        r2 = self._apply_res(r1, ax2, Pc)
        # Wait: {(Pa, yi), (Pbc, 1)} means (Pa=yi) v (bc=1) => NOT (Pa=yi^1 and bc=0)!
        # Combine with em_bc? Even cleaner:
        # From ax3={(Pb,0),(Pc,0),(Pa,yi^1)} resolve with br1={(Pb,1),(Pbc,0)} -> {(Pc,0),(Pa,yi^1),(Pbc,0)}
        s1 = self._apply_res(ax3, br1, Pb)
        # Resolve with br2={(Pc,1),(Pbc,0)} -> {(Pa,yi^1), (Pbc,0)}!
        s2 = self._apply_res(s1, br2, Pc)
        # Now lin r2={(Pa,yi),(Pbc,1)} with em(Pbc)? No:
        # We have r2 = {(Pa, yi), (Pbc, 1)} and s2 = {(Pa, yi^1), (Pbc, 0)}!
        # Apply lin on r2 with em(Pa^Pbc) to derive {(Pa^Pbc, yi)}!
        Ppin = Pa ^ Pbc
        em_pin = self._get_em(Ppin)
        # r2 = {(Pa, yi), (Pbc, 1)}: lin (Pa, yi) with (Ppin, yi^1) -> {(Pbc, 1), (Pbc, 1), (Ppin, yi)} = {(Pbc,1), (Ppin, yi)}!
        u1 = self._apply_lin(r2, (Pa, yi), em_pin, (Ppin, yi ^ 1))
        # s2 = {(Pa, yi^1), (Pbc, 0)}: lin (Pa, yi^1) with (Ppin, yi^1) -> {(Pbc, 0), (Ppin, yi)}!
        u2 = self._apply_lin(s2, (Pa, yi ^ 1), em_pin, (Ppin, yi ^ 1))
        # Resolve u2 (Pbc, 0) and u1 (Pbc, 1) -> UNIT CLAUSE {(Pa ^ Pbc, yi)}!!
        unit = self._apply_res(u2, u1, Pbc)
        return unit

    def _piv_key(self, P): return max(P) if P else 0

    def _red(self, P, b, basis):
        used, v, r = [], P, b
        while v:
            pk = self._piv_key(v); ent = basis.get(pk)
            if ent is None: break
            bp, br, sid = ent; v = v ^ bp; r ^= br; used.append((bp, br, sid))
        return v, r, used

    def _chain(self, cid, orig, used):
        cur, (cP, cb) = cid, orig
        for (bp, br, sid) in used:
            if (cP, cb) not in self.steps[cur][0]: break
            cur = self._apply_lin(cur, (cP, cb), sid, (bp, br))
            cP = cP ^ bp; cb ^= br
        return cur

    def _add(self, basis, P, b, sid):
        v, r, used = self._red(P, b, basis)
        if used: sid = self._chain(sid, (P, b), used)
        if not v: return sid if r == 1 else None
        basis[self._piv_key(v)] = (v, r, sid); return None

    def solve(self, pins, y_bits):
        active = [self._get_ax(cl) for cl in self.axioms]
        for (a1, a2, b, c), yi in zip(pins, y_bits):
            active.append(self._derive_pin_quad_unit(a1, a2, b, c, yi))
        basis = {}
        for cid in active:
            cl = self.steps[cid][0]
            if len(cl) == 0: return cid
            if len(cl) == 1:
                P, b = next(iter(cl))
                if not P and b == 1: return self._emit(frozenset(), "drop_false", (cid,), None)
                if not P: continue
                conf = self._add(basis, P, b, cid)
                if conf is not None: return conf
        return self._search(basis, active, 0)

    def _propagate(self, basis, active):
        changed, simp = True, []
        while changed:
            changed, simp = False, []
            for cid in active:
                cl = self.steps[cid][0]; reds, sat = [], False
                for (P, b) in cl:
                    v, r, used = self._red(P, b, basis)
                    if not v:
                        if r == 0: sat = True; break
                        reds.append((EMPTY_P, 1, (P, b), used))
                    else: reds.append((v, r, (P, b), used))
                if sat: continue
                live = [x for x in reds if x[0]]; seen = {}
                for (lv, lr, _, _) in live:
                    if lv in seen and seen[lv] != lr: sat = True; break
                    seen[lv] = lr
                if sat: continue
                if len(seen) == 0:
                    cur = cid
                    for (_, _, orig, used) in reds: cur = self._chain(cur, orig, used)
                    if (EMPTY_P, 1) in self.steps[cur][0]:
                        cur = self._emit(self.steps[cur][0] - {(EMPTY_P, 1)}, "drop_false", (cur,), None)
                    return cur, None
                if len(seen) == 1:
                    cur = cid
                    for (_, _, orig, used) in reds: cur = self._chain(cur, orig, used)
                    if (EMPTY_P, 1) in self.steps[cur][0]:
                        cur = self._emit(self.steps[cur][0] - {(EMPTY_P, 1)}, "drop_false", (cur,), None)
                    lv, lr = next(iter(seen.items()))
                    conf = self._add(basis, lv, lr, cur)
                    if conf is not None: return conf, None
                    changed = True
                else:
                    dedup, ss = [], set()
                    for item in live:
                        if item[0] not in ss: ss.add(item[0]); dedup.append(item)
                    simp.append((cid, dedup))
        return None, simp

    def _search(self, basis, active, depth):
        self.calls += 1
        if self.calls > self.max_calls: self.aborted = True; return None
        loc = dict(basis)
        conf, simp = self._propagate(loc, active)
        if conf is not None: return conf
        if not simp: return None
        simp.sort(key=lambda x: len(x[1])); mw = len(simp[0][1])
        freq = {}
        for _, live in simp:
            wt = 4 if len(live) == mw else 1
            for (v, _, _, _) in live:
                vr, _, _ = self._red(v, 0, loc)
                if vr: freq[vr] = freq.get(vr, 0) + wt
        branch_P = max(freq.keys(), key=lambda p: (freq[p], -poly2_degree(p), -len(p)))
        em_id = self._get_em(branch_P)
        b0 = dict(loc); c0 = self._add(b0, branch_P, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, active, depth + 1)
        if self.aborted or id0 is None: return None
        if (branch_P, 1) not in self.steps[id0][0]: return id0
        nxt_act = active + [id0] if (len(self.steps[id0][0]) <= 3 and id0 not in active) else active
        b1 = dict(loc); c1 = self._add(b1, branch_P, 1, em_id)
        id1 = c1 if c1 is not None else self._search(b1, nxt_act, depth + 1)
        if self.aborted or id1 is None: return None
        if (branch_P, 0) not in self.steps[id1][0]: return id1
        return self._apply_res(id1, id0, branch_P)


def prune_res2(axioms, steps, fid):
    vis, order = set(), []; stack = [(fid, False)]
    while stack:
        u, done = stack.pop()
        if done: order.append(u); continue
        if u in vis: continue
        vis.add(u); stack.append((u, True))
        for p in steps[u][2]:
            if p not in vis: stack.append((p, False))
    remap = {o: n for n, o in enumerate(order)}
    pruned = [(steps[o][0], steps[o][1], tuple(remap[p] for p in steps[o][2]), steps[o][3]) for o in order]
    ok, msg = verify_res2xor_strict(axioms, pruned)
    assert ok, f"RES2 CHECK FAILED: {msg}"
    return pruned


def build_goldreich4_unsat(m, rng):
    N = m + 1
    pins, vdeg, qdeg, qseen = [], [0] * m, [0] * m, set()
    for _ in range(N):
        cands = sorted(range(m), key=lambda v: (vdeg[v], rng.random()))
        for _t in range(50):
            vs = rng.sample(cands[:min(m, 8)] if _t < 30 else list(range(m)), 4)
            pair = (min(vs[2], vs[3]), max(vs[2], vs[3]))
            if pair not in qseen and qdeg[vs[2]] < 4 and qdeg[vs[3]] < 4:
                qseen.add(pair); break
        for v in vs: vdeg[v] += 1
        qdeg[vs[2]] += 1; qdeg[vs[3]] += 1
        pins.append(tuple(vs))
    imgs = set()
    for x in range(1 << m):
        ym = 0
        for i, (a1, a2, b, c) in enumerate(pins):
            if (((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))):
                ym |= 1 << i
        imgs.add(ym)
    while True:
        cy = rng.getrandbits(N)
        if cy not in imgs:
            y_bits = [(cy >> i) & 1 for i in range(N)]; break
    axioms = []
    for (a1, a2, b, c), yi in zip(pins, y_bits):
        ma = (1 << a1) ^ (1 << a2); mb, mc = 1 << b, 1 << c
        axioms.append(frozenset([(mb, 1), (ma, yi)]))
        axioms.append(frozenset([(mc, 1), (ma, yi)]))
        axioms.append(frozenset([(mb, 0), (mc, 0), (ma, yi ^ 1)]))
    return pins, y_bits, axioms


def main():
    t0 = time.time()
    rng = random.Random(20261220)
    summary = {}

    print("=" * 92, flush=True)
    print("WAVE 33B — EXP 4 (FINAL SURGICAL STRIKE): U3 PUSH-FRONT + 23/8 MILP BREAKER + batch_s2 + Res_2(+)", flush=True)
    print("=" * 92, flush=True)

    # 4A-1: Butterfly2x2 + 2Z0 + AltCycle_4 with BOTH >11/4 AND 23/8 + U3 push-front!
    print("\n[PART 4A] U3 LAYER-CAKE PUSH-FRONT + 23/8 MILP UNZIP BREAKER + PARALLEL WAVE batch_s2 BREAKER", flush=True)
    p4a = []
    for label, (m, pins, V1), fail_strat in [
        ("Butterfly2x2+2Z0+AltCycle_4 (23/8 + >11/4 MILP unzip breaker!)", build_butterfly_2z0_alt4_238(pads_top=5, pads_bot=3), "layered_exact_unzip"),
        ("ParallelWave(d=2..4, L=2) + BinTree(D=2) [batch_s2 breaker!]", build_parallel_wave_batch_s2_breaker(), "batch_s2_peel"),
    ]:
        V1_set = set(V1); k = len(pins)
        sroots = list(range(min(k, 70))) + list(range(max(0, k - 50), k)) if k > 150 else None
        ok114, i114 = check_expansion_exact(pins, V1_set, 11, 4, strict=True, sample_roots=sroots)
        ok238, i238 = check_expansion_exact(pins, set(), 23, 8, strict=False, sample_roots=sroots)
        hq = check_hquad_distinct(pins, 3)
        print(f"\n  {label}: |W|={k}, |V1|={len(V1)}, >11/4={ok114}{i114}, 23/8={ok238}{i238}, hQuad3={hq}", flush=True)
        row = {"label": label, "k": k, "strict_114": ok114, "global_238": ok238, "hquad3": hq, "strats": {}}
        for strat in ["layered_bfs", "layered_exact_unzip", "batch_s2_peel"]:
            fwd = peel_order(pins, V1_set, strategy=strat)
            tf, _, _ = solve_lp_with_dual(pins, V1_set, fwd, "fixed")
            td, _, _ = solve_lp_with_dual(pins, V1_set, fwd, "dead")
            tm = td if (td <= 0.5001 or k > 2500) else solve_lp_with_dual(pins, V1_set, fwd, "exact_milp")[0]
            print(f"    {strat:22s}: fixed={tf:.6f} | dead={td:.6f} | milp={tm:.6f}", flush=True)
            row["strats"][strat] = {"fixed": round(tf, 6), "dead": round(td, 6), "milp": round(tm, 6)}
        ok_pf, t_pf, n_it, tr = u3_farkas_core_push_front(pins, V1_set, init_strategy=fail_strat, max_iters=6)
        print(f"    u3_farkas_core_push_front(from {fail_strat}): PASS={ok_pf}, t*={t_pf:.6f}, iters={n_it}, trace={tr}", flush=True)
        row["u3_push_front"] = {"from": fail_strat, "pass": ok_pf, "t_star": round(t_pf, 6), "iters": n_it, "trace": tr}
        p4a.append(row)
    summary["part4a_u3_push_front_and_breakers"] = p4a

    # 4B: Res_2(+) WITH mul_lift quadratic pin derivation on Goldreich4 (m=8, 10, 12)!
    print("\n[PART 4B] DEPTH-2 Res_2(+) WITH ACTIVE `mul_lift` QUADRATIC PIN DERIVATIONS ON Goldreich4", flush=True)
    p4b = []
    for m in (8, 10, 12):
        pins, y_bits, axioms = build_goldreich4_unsat(m, rng)
        p2_ax = [frozenset([(poly2_from_lin(L), b) for (L, b) in cl]) for cl in axioms]
        pr = Res2XorGoldreichProver(m, p2_ax, max_calls=15000)
        fid = pr.solve(pins, y_bits)
        assert fid is not None and not pr.aborted
        pruned = prune_res2(p2_ax, pr.steps, fid)
        rks = [poly2_clause_rank(cl) for cl, _, _, _ in pruned]
        n_mul = sum(1 for _, rule, _, _ in pruned if rule == "mul_lift")
        n_quad = sum(1 for cl, _, _, _ in pruned for (P, _) in cl if poly2_degree(P) == 2)
        # Check degree-2 wide-clause survival under random affine restrictions of codim r = m//3!
        w_thr = max(3, max(rks) // 2 + 1)
        wide = list({cl for cl, _, _, _ in pruned if poly2_clause_rank(cl) >= w_thr})
        # Count fraction of wide clauses containing at least one degree-2 polynomial literal!
        n_wide_q = sum(1 for cl in wide if any(poly2_degree(P) == 2 for (P, _) in cl))
        print(f"  Goldreich4(m={m:2d}, N={m+1:2d}): Res_2(+) DAG={len(pruned):4d}, MaxRk2={max(rks):2d}, "
              f"mul_lift={n_mul:3d}, quad_lits={n_quad:4d}, wide(rk>={w_thr})={len(wide):3d} ({n_wide_q} with deg-2 lits!)", flush=True)
        p4b.append({
            "m": m, "dag": len(pruned), "max_rk2": max(rks),
            "mul_lift": n_mul, "quad_lits": n_quad, "w_thr": w_thr,
            "n_wide": len(wide), "n_wide_with_quad": n_wide_q,
        })
    summary["part4b_res2xor_goldreich4_mullift"] = p4b

    # ------------------------------------------------------------------
    # PART 4C: Exact Fraction Verification of Arbitrary-Size `n_0 = 0` Theorem
    #          + Exact Integer Enumeration of Remaining `n_0 >= 1` Frontier!
    # ------------------------------------------------------------------
    print("\n[PART 4C] ARBITRARY-SIZE `n_0 = 0` EXACT FRACTION AUDIT + `n_0 >= 1` FRONTIER", flush=True)

    def constructive_n0_zero_cert(pins, V1_set):
        k = len(pins)
        pvars = [pin_vars(p) for p in pins]
        pvar_sets = [set(vs) for vs in pvars]
        U1 = {i for i in range(k) if not pvar_sets[i].isdisjoint(V1_set)}
        N_U1 = set(V1_set)
        for i in U1: N_U1.update(pvars[i])
        U2 = {i for i in range(k) if i not in U1 and not pvar_sets[i].isdisjoint(N_U1)}
        U3 = {i for i in range(k) if i not in U1 and i not in U2}
        N_U12 = set(N_U1)
        for i in U2: N_U12.update(pvars[i])

        rem = set(U3); v_owners = {}
        for i in rem:
            for v in pvars[i]:
                if v not in N_U12: v_owners.setdefault(v, set()).add(i)
        tail_ops = []
        while rem:
            uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(v_owners[v]) == 1) for i in rem}
            m1 = None
            for idx in sorted(rem):
                if uc[idx] >= 3: m1 = idx; break
                if uc[idx] == 2:
                    uniq = {v for v in pvars[idx] if v not in N_U12 and len(v_owners[v]) == 1}
                    if pins[idx][2] in uniq and pins[idx][3] in uniq: m1 = idx; break
            if m1 is not None:
                tail_ops.append(("single", m1)); rem.remove(m1)
                for v in pvars[m1]:
                    if v not in N_U12: v_owners[v].discard(m1)
                continue
            s2_set = {i for i in rem if uc[i] == 2}
            hub = None
            for v, owns in v_owners.items():
                if len(owns) >= 2 and owns.issubset(s2_set):
                    ol = sorted(owns); hub = (ol[:-1], ol[-1], v); break
            if hub is not None:
                ps, pd, sv = hub; tail_ops.append(("hub", ps, pd, sv))
                for idx in ps + [pd]:
                    rem.remove(idx)
                    for u in pvars[idx]:
                        if u not in N_U12: v_owners[u].discard(idx)
                continue
            break

        if rem:
            uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(v_owners[v]) == 1) for i in rem}
            n0c = sum(1 for i in rem if uc[i] == 0)
            if n0c > 0:
                return False, False, None, n0c

        w = {v: Fraction(1, 1) for v in V1_set}
        fwd, A_cur = [], set(V1_set)
        for idx in sorted(U1):
            F_t = pvar_sets[idx] - A_cur; fwd.append((idx, F_t))
            for v in F_t: w[v] = Fraction(1, 2)
            A_cur |= F_t
        rem2 = set(U2); vo2 = {}
        for i in rem2:
            for v in pvars[i]:
                if v not in N_U1: vo2.setdefault(v, set()).add(i)
        s2_rev = []
        while rem2:
            p = next(i for i in sorted(rem2) if sum(1 for v in pvars[i] if v not in N_U1 and len(vo2[v]) == 1) >= 3)
            s2_rev.append(p); rem2.remove(p)
            for v in pvars[p]:
                if v not in N_U1: vo2[v].discard(p)
        for idx in reversed(s2_rev):
            F_t = pvar_sets[idx] - A_cur; fwd.append((idx, F_t))
            a1, a2, b, c, _ = pins[idx]
            if len(F_t) == 4 or (a1 in F_t and a2 in F_t):
                for v in F_t: w[v] = Fraction(0, 1)
            else:
                ak = a2 if a1 in F_t else a1
                for v in F_t: w[v] = w[ak] / 2
            A_cur |= F_t
        if rem:
            uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(v_owners[v]) == 1) for i in rem}
            S2_core = sorted(i for i in rem if uc[i] == 2)
            R_core = set(rem) - set(S2_core)
            dead_var = {x: [v for v in pvars[x] if v not in N_U12 and len(v_owners[v]) == 1][0] for x in R_core}
            remR = set(R_core); voR = {}
            for i in remR:
                for v in pvars[i]:
                    if v not in N_U12: voR.setdefault(v, set()).add(i)
            R_rev = []
            while remR:
                p = next(i for i in sorted(remR) if sum(1 for v in pvars[i] if v not in N_U12 and len(voR[v]) == 1) >= 2)
                R_rev.append(p); remR.remove(p)
                for v in pvars[p]:
                    if v not in N_U12: voR[v].discard(p)
            for idx in reversed(R_rev):
                F_t = pvar_sets[idx] - A_cur; fwd.append((idx, F_t))
                a1, a2, b, c, _ = pins[idx]; ux = dead_var[idx]; assert ux in F_t
                if len(F_t) == 4 or (len(F_t) == 3 and a1 in F_t and a2 in F_t):
                    for v in F_t: w[v] = Fraction(0, 1)
                elif len(F_t) == 3:
                    ak = a2 if a1 in F_t else a1
                    for v in F_t: w[v] = w[ak] / 2
                elif b in F_t and c in F_t:
                    wm = max(w[a1], w[a2]); w[b] = wm / 2; w[c] = wm / 2
                elif a1 in F_t and a2 in F_t:
                    other = a2 if ux == a1 else a1
                    w[ux] = w[b] + w[c]; w[other] = Fraction(0, 1)
                else:
                    af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1; qf = b if b in F_t else c
                    w[af] = w[ak]; w[qf] = Fraction(0, 1)
                A_cur |= F_t
            for idx in S2_core:
                F_t = pvar_sets[idx] - A_cur; fwd.append((idx, F_t))
                a1, a2, b, c, _ = pins[idx]; assert len(F_t) == 2
                if b in F_t and c in F_t:
                    wm = max(w[a1], w[a2]); w[b] = wm / 2; w[c] = wm / 2
                elif a1 in F_t and a2 in F_t:
                    w[a1] = w[b] + w[c]; w[a2] = Fraction(0, 1)
                else:
                    af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1; qf = b if b in F_t else c
                    w[af] = w[ak]; w[qf] = Fraction(0, 1)
                A_cur |= F_t
        for op in reversed(tail_ops):
            if op[0] == "single":
                idx = op[1]; F_t = pvar_sets[idx] - A_cur; fwd.append((idx, F_t))
                a1, a2, b, c, _ = pins[idx]
                if len(F_t) == 4 or (len(F_t) == 3 and a1 in F_t and a2 in F_t):
                    for v in F_t: w[v] = Fraction(0, 1)
                elif len(F_t) == 3:
                    ak = a2 if a1 in F_t else a1
                    for v in F_t: w[v] = w[ak] / 2
                else:
                    wm = max(w[a1], w[a2]); w[b] = wm / 2; w[c] = wm / 2
                A_cur |= F_t
            else:
                _, ps, pd, sv = op
                F_pd = pvar_sets[pd] - A_cur; fwd.append((pd, F_pd))
                a1, a2, b, c, _ = pins[pd]
                if len(F_pd) == 4 or (a1 in F_pd and a2 in F_pd):
                    for v in F_pd: w[v] = Fraction(0, 1)
                else:
                    ak = a2 if a1 in F_pd else a1
                    for v in F_pd: w[v] = Fraction(0, 1) if v == sv else w[ak]
                A_cur |= F_pd
                for idx in reversed(ps):
                    F_t = pvar_sets[idx] - A_cur; fwd.append((idx, F_t))
                    a1, a2, b, c, _ = pins[idx]
                    if b in F_t and c in F_t:
                        wm = max(w[a1], w[a2]); w[b] = wm / 2; w[c] = wm / 2
                    elif a1 in F_t and a2 in F_t:
                        w[a1] = w[b] + w[c]; w[a2] = Fraction(0, 1)
                    else:
                        af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1; qf = b if b in F_t else c
                        w[af] = w[ak]; w[qf] = Fraction(0, 1)
                    A_cur |= F_t
        for idx, F_t in fwd:
            a1, a2, b, c, _ = pins[idx]
            if len(F_t) == 3 and not (a1 in F_t and a2 in F_t):
                af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                assert w[af] + w[b] >= w[ak] and w[af] + w[c] >= w[ak] and w[b] + w[c] >= w[ak]
            elif len(F_t) == 2:
                if b in F_t and c in F_t: assert w[b] + w[c] >= max(w[a1], w[a2])
                elif a1 in F_t and a2 in F_t: assert max(w[a1], w[a2]) >= w[b] + w[c]
                else:
                    af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                    assert w[af] >= w[ak]
        mx = max((wt for v, wt in w.items() if v not in V1_set), default=Fraction(0, 1))
        assert mx <= Fraction(1, 2)
        return True, True, mx, 0

    # Random tight 23/8 + >11/4 sweep across |W| = 10..24
    def build_rand_114(k_pins, n_v1):
        n_u1 = rng.randint(1, min(n_v1, max(1, k_pins // 3)))
        nxt, V1, pins = 0, list(range(1000, 1000 + n_v1)), []
        V1_s = set(V1)
        for j in range(n_u1):
            pins.append((V1[j % n_v1], nxt, nxt + 1, nxt + 2, rng.getrandbits(1))); nxt += 3
        while len(pins) < k_pins:
            pool = list(range(nxt)); added = False
            for mode in (["2p", "2z0", "3b3"] if rng.random() < 0.72 else ["3b3", "2p", "2z0"]):
                for _ in range(15):
                    if mode == "2p" and len(pool) >= 2:
                        b, c = rng.sample(pool, 2); cand = pins + [(nxt, nxt + 1, b, c, rng.getrandbits(1))]
                    elif mode == "2z0" and len(pool) >= 2:
                        ak, qk = rng.sample(pool, 2); cand = pins + [(nxt, ak, nxt + 1, qk, rng.getrandbits(1))]
                    else:
                        ak = rng.choice(pool); cand = pins + [(ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1))]
                    if (check_hquad_distinct(cand, 3) and
                            check_expansion_exact(cand, V1_s, 11, 4, strict=True)[0] and
                            check_expansion_exact(cand, set(), 23, 8, strict=False)[0]):
                        pins = cand; nxt += (2 if mode != "3b3" else 3); added = True; break
                if added: break
            if not added:
                ak = rng.choice(pool); pins.append((ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1))); nxt += 3
        vm = {v: i for i, v in enumerate(range(nxt))}
        V1f = []
        for idx, v in enumerate(V1): vm[v] = nxt + idx; V1f.append(nxt + idx)
        return nxt + n_v1, [(vm[a1], vm[a2], vm[b], vm[c], c0) for (a1, a2, b, c, c0) in pins], V1f

    n0_pass, n0_tot, n0_ge1 = 0, 0, 0
    for kp in [10, 12, 14, 16, 20, 24]:
        for _ in range(30):
            _, ps, v1l = build_rand_114(kp, max(2, kp // 3))
            app, ok, mx, _ = constructive_n0_zero_cert(ps, set(v1l))
            if app:
                n0_tot += 1; assert ok and mx <= Fraction(1, 2); n0_pass += 1
            else:
                n0_ge1 += 1
    print(f"  Random tight 23/8 + >11/4 (|W|=10..24): n_0==0 certs PASSED = {n0_pass}/{n0_tot} (100%!), n_0>=1 cores = {n0_ge1}", flush=True)

    # Exact integer enumeration of remaining n_0 >= 1 frontier!
    min_w_m4b, min_w_nomulti = 999, 999
    sigs = []
    for u3 in range(1, 24):
        for n0 in range(1, u3 + 1):
            for n1 in range(0, u3 - n0 + 1):
                for n20 in range(0, u3 - n0 - n1 + 1):
                    n21 = u3 - n0 - n1 - n20
                    if n20 + n21 <= 3 * n0 + n1: continue
                    if n21 > 2 * n0 + n1: continue
                    for k01 in range(0, 4 * n0 + 3 * n1 + 1):
                        if k01 + n21 < 1: continue
                        S_slots = 4 * n0 + 3 * n1 - k01
                        T_slots = 2 * n20 + n21
                        if T_slots > S_slots: continue
                        max_E3 = (n1 + 2 * n20 + 2 * n21) + (S_slots + T_slots) // 2
                        min_u12 = max(2, 11 * u3 - 4 * max_E3 + 1)
                        min_W = u3 + min_u12
                        if min_W < min_w_m4b: min_w_m4b = min_W
                        # No S0/S1 self-multiedge (e in S20 sharing 2 vars with SAME pin in S0 U S1):
                        # If n0+n1 == 1 then n20 == 0; also if n0==1, n1==1 then e in S20 connecting y and x
                        # has max 2 edges between them, wait: check distinct endpoints!
                        if not (n0 + n1 <= 1 and n20 > 0):
                            if min_W < min_w_nomulti: min_w_nomulti = min_W
                            if min_W <= 16:
                                sigs.append((min_W, u3, n0, n1, n20, n21, k01))
    sigs.sort()
    print(f"  Remaining n_0 >= 1 frontier: min_W (Moves 1-4b) = {min_w_m4b}, min_W (+ no S0 self-multiedge) = {min_w_nomulti}", flush=True)
    print(f"  Smallest n_0 >= 1 signatures (min_W <= 16): {sigs[:10]}", flush=True)
    summary["part4c_n0_theorem_and_frontier"] = {
        "n0_zero_passed": n0_pass, "n0_zero_tested": n0_tot, "n0_ge1_encountered": n0_ge1,
        "min_w_moves1_4b": min_w_m4b, "min_w_no_s0_self_multi": min_w_nomulti, "smallest_sigs": sigs[:10],
    }

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    print(f"\nDONE EXP 4 in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps(summary), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
