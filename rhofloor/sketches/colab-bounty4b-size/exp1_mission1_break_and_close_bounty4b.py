#!/usr/bin/env python3
"""
Wave 33B — Exp 1 (Mission 1): Closing Bounty #4B (|W| >= 13) from ALL 3 Angles!
  Part 1A: Hostile Refutation Test of Wave 30B's `layered_exact_unzip` (via
           Alternating-(S_1, S_0)-Cycle + BinTree) & `smart_2P` audit of BinTree(D=3, C_8)
           + 2x2 Butterfly BinTree + 2-Layer Shell Breaker vs. `batch_s2_peel`
           and our BRAND-NEW `safe_forward_build`!
  Part 1B: Massive Hostile Evolutionary Attacker DIRECTLY targeting `safe_forward_build`
           (under strict >11/4 + global 23/8 + Delta_Q<=3, AND strict >11/4 only,
           AND strict >5/2 control) across |W| = 8..28, hunting for ANY t* > 0.500!
  Part 1C: Exact Structural Anatomy of `safe_forward_build` at every step (tracking
           whether ANY safe 2-P step EVER has w(b)+w(c) > 1/2, and why!).
  Part 1D: Angle (B) — Exact F_2 Linear System for Global Non-Peeling StrictDegDrop
           (odd-sized fiber subsets S(alpha) <= V_W(alpha) with deg(sum beta^T) < |T|)
           on tight >11/4, exact 11/4, >5/2, and W_star2 graphs!
"""

import itertools
import json
import random
import time
from collections import deque
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csc_matrix


def pin_vars(pin):
    return (pin[0], pin[1], pin[2], pin[3])


def check_hquad_distinct(pins, max_quad_deg=None):
    seen = set()
    qdeg = {}
    for p in pins:
        b, c = p[2], p[3]
        pair = (b, c) if b < c else (c, b)
        if pair in seen:
            return False
        seen.add(pair)
        if max_quad_deg is not None:
            qdeg[b] = qdeg.get(b, 0) + 1
            qdeg[c] = qdeg.get(c, 0) + 1
            if qdeg[b] > max_quad_deg or qdeg[c] > max_quad_deg:
                return False
    return True


def _dinic_maxflow(n_nodes, adj, s, t):
    flow = 0
    INF = 10**12
    while True:
        level = [-1] * n_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * n_nodes

        def dfs(u, pushed):
            if u == t:
                return pushed
            while it[u] < len(adj[u]):
                edge = adj[u][it[u]]
                v, cap, rev = edge
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        edge[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(s, INF)
            if pushed == 0:
                break
            flow += pushed
    return flow, level


def check_expansion_exact(pins, V1_set, num, den, strict=True, sample_roots=None):
    k = len(pins)
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    n_vars = len(ext_vars)
    v2i = {v: i for i, v in enumerate(ext_vars)}
    if k <= 12 and sample_roots is None:
        pmasks = []
        for p in pins:
            m = 0
            for v in pin_vars(p):
                if v not in V1_set:
                    m |= 1 << v2i[v]
            pmasks.append(m)
        unions = [0] * (1 << k)
        min_sl = 10**9
        for mask in range(1, 1 << k):
            lsb = mask & -mask
            idx = lsb.bit_length() - 1
            u = unions[mask ^ lsb] | pmasks[idx]
            unions[mask] = u
            sz = mask.bit_count()
            uc = u.bit_count()
            sl = den * uc - num * sz
            if sl < min_sl:
                min_sl = sl
            if (strict and sl <= 0) or ((not strict) and sl < 0):
                return False, (sz, uc, sl)
        return True, (k, n_vars, min_sl)

    pin_vidx = [[v2i[v] for v in pin_vars(p) if v not in V1_set] for p in pins]
    INF = 10**9
    n_nodes = 2 + k + n_vars
    min_slack = 10**9
    worst = None
    roots = range(k) if sample_roots is None else sample_roots
    for r in roots:
        adj = [[] for _ in range(n_nodes)]

        def add_edge(u, v, cap):
            adj[u].append([v, cap, len(adj[v])])
            adj[v].append([u, 0, len(adj[u]) - 1])

        for i in range(k):
            add_edge(0, 2 + i, INF if i == r else num)
            for vi in pin_vidx[i]:
                add_edge(2 + i, 2 + k + vi, INF)
        for vi in range(n_vars):
            add_edge(2 + k + vi, 1, den)
        mf, level = _dinic_maxflow(n_nodes, adj, 0, 1)
        val = mf - num * k
        if val < min_slack:
            min_slack = val
            W_bad = [i for i in range(k) if level[2 + i] >= 0]
            ext_bad = set()
            for i in W_bad:
                ext_bad.update(pin_vidx[i])
            worst = (len(W_bad), len(ext_bad), val)
        if (strict and val <= 0) or ((not strict) and val < 0):
            return False, worst
    return True, (k, n_vars, min_slack)


def compute_bfs_pin_distances(pins, V1_set):
    k = len(pins)
    var_to_pins = {}
    for i, p in enumerate(pins):
        for v in pin_vars(p):
            var_to_pins.setdefault(v, []).append(i)
    dist = {i: 10**6 for i in range(k)}
    q = deque()
    for v in V1_set:
        for i in var_to_pins.get(v, []):
            if dist[i] > 1:
                dist[i] = 1
                q.append(i)
    while q:
        u = q.popleft()
        for v in pin_vars[u] if False else pin_vars(pins[u]):
            for nxt in var_to_pins.get(v, []):
                if dist[nxt] > dist[u] + 1:
                    dist[nxt] = dist[u] + 1
                    q.append(nxt)
    return dist


def is_ge2_peelable_fast(pvar_sets, rem_set, base_vars):
    """Exact linear-time confluent >=2-unique peeling check."""
    if not rem_set:
        return True
    v_owners = {}
    for i in rem_set:
        for v in pvar_sets[i]:
            if v not in base_vars:
                v_owners.setdefault(v, set()).add(i)
    uc = {}
    q = deque()
    in_q = set()
    for i in rem_set:
        c = 0
        for v in pvar_sets[i]:
            if v not in base_vars and len(v_owners[v]) == 1:
                c += 1
        uc[i] = c
        if c >= 2:
            q.append(i)
            in_q.add(i)
    removed = 0
    alive = set(rem_set)
    while q:
        i = q.popleft()
        if i not in alive:
            continue
        alive.remove(i)
        removed += 1
        for v in pvar_sets[i]:
            if v not in base_vars:
                owners = v_owners[v]
                owners.discard(i)
                if len(owners) == 1:
                    j = next(iter(owners))
                    if j in alive:
                        uc[j] += 1
                        if uc[j] >= 2 and j not in in_q:
                            q.append(j)
                            in_q.add(j)
    return removed == len(rem_set)


def peel_order_strategy(pins, V1_set, strategy="layered_exact_unzip"):
    k = len(pins)
    pvars = [pin_vars(p) for p in pins]
    pvar_sets = [set(vs) for vs in pvars]
    bfs = compute_bfs_pin_distances(pins, V1_set)
    U1 = {i for i in range(k) if not pvar_sets[i].isdisjoint(V1_set)}
    N_U1 = set(V1_set)
    for i in U1:
        N_U1.update(pvars[i])
    U2 = {i for i in range(k) if i not in U1 and not pvar_sets[i].isdisjoint(N_U1)}
    U3 = {i for i in range(k) if i not in U1 and i not in U2}
    N_U12 = set(N_U1)
    for i in U2:
        N_U12.update(pvars[i])

    def run_phase(rem_phase, base_vars, sk):
        rem = set(rem_phase)
        v_owners = {}
        for i in rem:
            for v in pvars[i]:
                if v not in base_vars:
                    v_owners.setdefault(v, set()).add(i)
        seq = []
        while rem:
            uniq_cnt = {
                i: sum(1 for v in pvars[i] if v not in base_vars and len(v_owners[v]) == 1)
                for i in rem
            }
            if sk == "batch_s2":
                # First peel any >=3-unique or Block-4
                ge3 = []
                for idx in rem:
                    lu = uniq_cnt[idx]
                    if lu < 2:
                        continue
                    uniq = [v for v in pvars[idx] if v not in base_vars and len(v_owners[v]) == 1]
                    a1, a2, b, c, _ = pins[idx]
                    is_b4 = (b in uniq and c in uniq)
                    if lu >= 3 or is_b4:
                        ge3.append((lu, is_b4, idx, set(uniq)))
                if ge3:
                    ge3.sort(reverse=True)
                    _, _, idx, uniq = ge3[0]
                    seq.append((idx, uniq))
                    rem.remove(idx)
                    for v in pvars[idx]:
                        if v not in base_vars:
                            v_owners[v].discard(idx)
                    continue
                # Else check Move 2 (adjacent 2-unique)
                s2 = [idx for idx in rem if uniq_cnt[idx] == 2]
                if not s2:
                    return None
                adj_pair = None
                for idx in s2:
                    for v in pvars[idx]:
                        if v not in base_vars and len(v_owners[v]) == 2:
                            other = [j for j in v_owners[v] if j != idx][0]
                            if uniq_cnt[other] == 2:
                                adj_pair = idx
                                break
                    if adj_pair is not None:
                        break
                if adj_pair is not None:
                    uniq = {v for v in pvars[adj_pair] if v not in base_vars and len(v_owners[v]) == 1}
                    seq.append((adj_pair, uniq))
                    rem.remove(adj_pair)
                    for v in pvars[adj_pair]:
                        if v not in base_vars:
                            v_owners[v].discard(adj_pair)
                    continue
                # Independent set S2: peel ALL of S2 at once!
                for idx in sorted(s2):
                    uniq = {v for v in pvars[idx] if v not in base_vars and len(v_owners[v]) == 1}
                    seq.append((idx, uniq))
                    rem.remove(idx)
                    for v in pvars[idx]:
                        if v not in base_vars:
                            v_owners[v].discard(idx)
                continue

            best = None
            best_idx = None
            best_uniq = None
            for idx in rem:
                lu = uniq_cnt[idx]
                if lu < 2:
                    continue
                uniq = [v for v in pvars[idx] if v not in base_vars and len(v_owners[v]) == 1]
                a1, a2, b, c, _ = pins[idx]
                is_b4 = (b in uniq and c in uniq)
                if sk == "bfs":
                    key = (bfs[idx], lu >= 3, lu, is_b4, idx)
                elif sk == "exact_unzip":
                    u3_cnt = 0
                    u2_cnt = 0
                    in_base = sum(1 for v in pvars[idx] if v in base_vars)
                    if lu == 2 and not is_b4:
                        nb_gain = {}
                        for v in pvars[idx]:
                            if v not in base_vars and len(v_owners[v]) == 2:
                                for j in v_owners[v]:
                                    if j != idx:
                                        nb_gain[j] = nb_gain.get(j, 0) + 1
                        for j, g in nb_gain.items():
                            if uniq_cnt[j] + g >= 3:
                                u3_cnt += 1
                            elif uniq_cnt[j] + g == 2 and uniq_cnt[j] < 2:
                                u2_cnt += 1
                    key = (lu >= 3, lu, is_b4, u3_cnt > 0, u3_cnt, in_base == 2, u2_cnt, -bfs[idx], idx)
                else:
                    key = (lu, is_b4, idx)
                if best is None or key > best:
                    best = key
                    best_idx = idx
                    best_uniq = set(uniq)
            if best_idx is None:
                return None
            seq.append((best_idx, best_uniq))
            rem.remove(best_idx)
            for v in pvars[best_idx]:
                if v not in base_vars:
                    v_owners[v].discard(best_idx)
        return seq

    if strategy in ("safe_forward_build", "safe_forward_connected"):
        # Build U1, then U2 (by reverse-peeling U2), then U3 FORWARD!
        s2 = run_phase(U2, N_U1, "exact_unzip")
        if s2 is None:
            return None
        fwd = []
        A_cur = set(V1_set)
        w_est = {v: 1.0 for v in V1_set}
        for idx in sorted(U1):
            F_t = pvar_sets[idx] - A_cur
            fwd.append((idx, F_t, set(A_cur)))
            for v in F_t:
                w_est[v] = 0.5
            A_cur |= F_t
        for idx, _ in reversed(s2):
            F_t = pvar_sets[idx] - A_cur
            fwd.append((idx, F_t, set(A_cur)))
            a1, a2, b, c, _ = pins[idx]
            if len(F_t) == 4 or (len(F_t) == 3 and a1 in F_t and a2 in F_t):
                for v in F_t:
                    w_est[v] = 0.0
            elif len(F_t) == 3:
                ak = a2 if a1 in F_t else a1
                for v in F_t:
                    w_est[v] = w_est.get(ak, 0.5) * 0.5
            elif len(F_t) == 2:
                if b in F_t and c in F_t:
                    wm = max(w_est.get(a1, 0.5), w_est.get(a2, 0.5))
                    for v in F_t:
                        w_est[v] = wm * 0.5
                elif a1 in F_t and a2 in F_t:
                    w_est[a1] = w_est.get(b, 0.5) + w_est.get(c, 0.5)
                    w_est[a2] = 0.0
                else:
                    af = a1 if a1 in F_t else a2
                    ak = a2 if a1 in F_t else a1
                    qf = b if b in F_t else c
                    w_est[af] = w_est.get(ak, 0.5)
                    w_est[qf] = 0.0
            else:
                return None
            A_cur |= F_t

        rem = set(U3)
        if not is_ge2_peelable_fast(pvar_sets, rem, A_cur):
            return None
        stats = {"safe_2p_max_sum": 0.0, "n_2p_steps": 0, "n_unsafe_skips": 0}
        while rem:
            cands = []
            for idx in rem:
                F_t = pvar_sets[idx] - A_cur
                lf = len(F_t)
                if lf < 2:
                    continue
                a1, a2, b, c, _ = pins[idx]
                if strategy == "safe_forward_connected":
                    # Connected-first: Block 2 (touching A_cur!) -> Block 3 -> Block 4 -> Block 1 (disconnected) -> 2-Z0 -> 2-P!
                    if lf == 3 and a1 in F_t and a2 in F_t:
                        prio = (0, 0.0, idx)
                    elif lf == 3:
                        ak = a2 if a1 in F_t else a1
                        prio = (1, w_est[ak] * 0.5, idx)
                    elif lf == 2 and b in F_t and c in F_t:
                        prio = (2, max(w_est[a1], w_est[a2]) * 0.5, idx)
                    elif lf == 4:
                        prio = (3, 0.0, idx)
                    elif a1 in F_t and a2 in F_t:
                        prio = (5, w_est[b] + w_est[c], idx)
                    else:
                        ak = a2 if a1 in F_t else a1
                        prio = (4, w_est[ak], idx)
                else:
                    if lf == 4:
                        prio = (0, 0.0, idx)
                    elif lf == 3 and a1 in F_t and a2 in F_t:
                        prio = (1, 0.0, idx)
                    elif lf == 3:
                        ak = a2 if a1 in F_t else a1
                        prio = (2, w_est[ak] * 0.5, idx)
                    elif b in F_t and c in F_t:
                        prio = (3, max(w_est[a1], w_est[a2]) * 0.5, idx)
                    elif a1 in F_t and a2 in F_t:
                        prio = (5, w_est[b] + w_est[c], idx)
                    else:
                        ak = a2 if a1 in F_t else a1
                        prio = (4, w_est[ak], idx)
                cands.append((prio, idx, F_t))
            cands.sort(key=lambda x: x[0])
            chosen = None
            for prio, idx, F_t in cands:
                rem_next = rem - {idx}
                A_next = A_cur | F_t
                if is_ge2_peelable_fast(pvar_sets, rem_next, A_next):
                    chosen = (prio, idx, F_t)
                    break
                stats["n_unsafe_skips"] += 1
            if chosen is None:
                return None
            prio, idx, F_t = chosen
            fwd.append((idx, F_t, set(A_cur)))
            a1, a2, b, c, _ = pins[idx]
            lf = len(F_t)
            if lf == 4 or (lf == 3 and a1 in F_t and a2 in F_t):
                for v in F_t:
                    w_est[v] = 0.0
            elif lf == 3:
                ak = a2 if a1 in F_t else a1
                for v in F_t:
                    w_est[v] = w_est[ak] * 0.5
            elif b in F_t and c in F_t:
                wm = max(w_est[a1], w_est[a2])
                for v in F_t:
                    w_est[v] = wm * 0.5
            elif a1 in F_t and a2 in F_t:
                s = w_est[b] + w_est[c]
                stats["n_2p_steps"] += 1
                if s > stats["safe_2p_max_sum"]:
                    stats["safe_2p_max_sum"] = s
                d1 = sum(1 for j in rem if j != idx and a1 in pvar_sets[j])
                d2 = sum(1 for j in rem if j != idx and a2 in pvar_sets[j])
                if d1 <= d2:
                    w_est[a1] = s
                    w_est[a2] = 0.0
                else:
                    w_est[a2] = s
                    w_est[a1] = 0.0
            else:
                af = a1 if a1 in F_t else a2
                ak = a2 if a1 in F_t else a1
                qf = b if b in F_t else c
                w_est[af] = w_est[ak]
                w_est[qf] = 0.0
            A_cur |= F_t
            rem.remove(idx)
        return fwd

    sk = {"layered_bfs": "bfs", "layered_exact_unzip": "exact_unzip", "batch_s2_peel": "batch_s2"}[strategy]
    s3 = run_phase(U3, N_U12, sk)
    s2 = run_phase(U2, N_U1, sk) if s3 is not None else None
    if s3 is None or s2 is None:
        return None
    peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    fwd = []
    A_cur = set(V1_set)
    for idx, _ in reversed(peel_rev):
        F_t = pvar_sets[idx] - A_cur
        fwd.append((idx, F_t, set(A_cur)))
        A_cur |= F_t
    return fwd


def solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p_mode="fixed"):
    """
    smart_2p_mode:
      - 'fixed': always w(a1) >= w(b) + w(c) (Wave 30B conservative)
      - 'dead':  orient 2-P weight onto whichever of {a1, a2} has FEWER future uses!
      - 'exact_milp': EXACT global MILP over all binary choices y_t in {0,1} for 2-P steps
                      (w(a1) >= w(b)+w(c) OR w(a2) >= w(b)+w(c))!
    """
    all_vars = sorted({v for p in pins for v in pin_vars(p)} | set(V1_set))
    ext_vars = [v for v in all_vars if v not in V1_set]
    n_ext = len(ext_vars)
    if n_ext == 0:
        return 0.0, []
    v2col = {v: i for i, v in enumerate(ext_vars)}

    # Future use counts for 'dead' mode
    future_cnt = [{} for _ in range(len(fwd))]
    acc = {}
    for t in range(len(fwd) - 1, -1, -1):
        future_cnt[t] = dict(acc)
        idx, _, _ = fwd[t]
        for v in pin_vars(pins[idx]):
            acc[v] = acc.get(v, 0) + 1

    # Identify 2P steps
    p2_indices = []
    step_types = []
    for t, (idx, F_t, _) in enumerate(fwd):
        a1, a2, b, c, _ = pins[idx]
        if len(F_t) == 4:
            step_types.append("B1-4")
        elif len(F_t) == 3:
            step_types.append("B2-3" if (a1 in F_t and a2 in F_t) else "B3-3")
        elif len(F_t) == 2:
            if b in F_t and c in F_t:
                step_types.append("B4-2")
            elif a1 in F_t and a2 in F_t:
                step_types.append("2P")
                p2_indices.append(t)
            else:
                step_types.append("2Z0")
        else:
            return 999.0, ["FAIL"]

    if smart_2p_mode == "exact_milp" and len(p2_indices) > 0:
        n_bin = len(p2_indices)
        n_dec = n_ext + 1 + n_bin  # [w_0..w_{n_ext-1}, t_obj, y_0..y_{n_bin-1}]
        c_obj = np.zeros(n_dec)
        c_obj[n_ext] = 1.0
        rows = [[(i, 1.0), (n_ext, -1.0)] for i in range(n_ext)]
        rhs = [0.0] * n_ext
        BIG_M = 4.0

        def add_ge(lhs_terms, rhs_terms, extra_terms=None, extra_const=0.0):
            r = {}
            rc = extra_const
            for v, coef in lhs_terms:
                if v in V1_set:
                    rc += coef
                else:
                    col = v2col[v]
                    r[col] = r.get(col, 0.0) - coef
            for v, coef in rhs_terms:
                if v in V1_set:
                    rc -= coef
                else:
                    col = v2col[v]
                    r[col] = r.get(col, 0.0) + coef
            if extra_terms:
                for col, coef in extra_terms:
                    r[col] = r.get(col, 0.0) + coef
            rows.append(list(r.items()))
            rhs.append(rc)

        p2_map = {t: k for k, t in enumerate(p2_indices)}
        for t, (idx, F_t, _) in enumerate(fwd):
            a1, a2, b, c, _ = pins[idx]
            st = step_types[t]
            if st == "B3-3":
                af = a1 if a1 in F_t else a2
                ak = a2 if a1 in F_t else a1
                add_ge([(af, 1.0), (b, 1.0)], [(ak, 1.0)])
                add_ge([(af, 1.0), (c, 1.0)], [(ak, 1.0)])
                add_ge([(b, 1.0), (c, 1.0)], [(ak, 1.0)])
            elif st == "B4-2":
                add_ge([(b, 1.0), (c, 1.0)], [(a1, 1.0)])
                add_ge([(b, 1.0), (c, 1.0)], [(a2, 1.0)])
            elif st == "2Z0":
                af = a1 if a1 in F_t else a2
                ak = a2 if a1 in F_t else a1
                add_ge([(af, 1.0)], [(ak, 1.0)])
            elif st == "2P":
                ycol = n_ext + 1 + p2_map[t]
                # If y=0: w(a1) >= w(b) + w(c)   => w(b)+w(c)-w(a1) - BIG_M * y <= 0
                add_ge([(a1, 1.0)], [(b, 1.0), (c, 1.0)], extra_terms=[(ycol, -BIG_M)], extra_const=0.0)
                # If y=1: w(a2) >= w(b) + w(c)   => w(b)+w(c)-w(a2) + BIG_M * y <= BIG_M
                add_ge([(a2, 1.0)], [(b, 1.0), (c, 1.0)], extra_terms=[(ycol, BIG_M)], extra_const=BIG_M)

        A = lil_matrix((len(rows), n_dec))
        for ri, items in enumerate(rows):
            for col, val in items:
                A[ri, col] = val
        integrality = np.zeros(n_dec, dtype=int)
        integrality[n_ext + 1:] = 1
        lb = np.zeros(n_dec)
        ub = np.full(n_dec, 2.0)
        ub[n_ext + 1:] = 1.0
        res = milp(c=c_obj, integrality=integrality,
                   bounds=Bounds(lb, ub),
                   constraints=LinearConstraint(A.tocsc(), -np.inf, np.array(rhs)),
                   options={"time_limit": 15.0})
        if not res.success:
            return 999.0, step_types
        return float(res.fun), step_types

    n_dec = n_ext + 1
    c_obj = np.zeros(n_dec)
    c_obj[n_ext] = 1.0
    rows = [[(i, 1.0), (n_ext, -1.0)] for i in range(n_ext)]
    rhs = [0.0] * n_ext

    def add_ge(lhs_terms, rhs_terms):
        r = {}
        rc = 0.0
        for v, coef in lhs_terms:
            if v in V1_set:
                rc += coef
            else:
                col = v2col[v]
                r[col] = r.get(col, 0.0) - coef
        for v, coef in rhs_terms:
            if v in V1_set:
                rc -= coef
            else:
                col = v2col[v]
                r[col] = r.get(col, 0.0) + coef
        rows.append(list(r.items()))
        rhs.append(rc)

    for t, (idx, F_t, _) in enumerate(fwd):
        a1, a2, b, c, _ = pins[idx]
        st = step_types[t]
        if st == "B3-3":
            af = a1 if a1 in F_t else a2
            ak = a2 if a1 in F_t else a1
            add_ge([(af, 1.0), (b, 1.0)], [(ak, 1.0)])
            add_ge([(af, 1.0), (c, 1.0)], [(ak, 1.0)])
            add_ge([(b, 1.0), (c, 1.0)], [(ak, 1.0)])
        elif st == "B4-2":
            add_ge([(b, 1.0), (c, 1.0)], [(a1, 1.0)])
            add_ge([(b, 1.0), (c, 1.0)], [(a2, 1.0)])
        elif st == "2Z0":
            af = a1 if a1 in F_t else a2
            ak = a2 if a1 in F_t else a1
            add_ge([(af, 1.0)], [(ak, 1.0)])
        elif st == "2P":
            if smart_2p_mode == "dead":
                f1 = future_cnt[t].get(a1, 0)
                f2 = future_cnt[t].get(a2, 0)
                target = a1 if f1 <= f2 else a2
            else:
                target = a1
            add_ge([(target, 1.0)], [(b, 1.0), (c, 1.0)])

    A = lil_matrix((len(rows), n_dec))
    for ri, items in enumerate(rows):
        for col, val in items:
            A[ri, col] = val
    res = linprog(c_obj, A_ub=A.tocsc(), b_ub=np.array(rhs),
                  bounds=[(0.0, None)] * n_dec, method="highs")
    if not res.success:
        return 999.0, step_types
    return float(res.fun), step_types


# ============================================================================
# Adversarial Constructions (Part 1A)
# ============================================================================

def build_bintree_c8_d3():
    """Wave 30B BinTree(D=3, C_8, pads=2) (|W|=149)."""
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph
    def add_c8():
        vp = new_v1()
        ring = alloc(8); u0 = alloc(1)
        pins_body.append((vp, u0, ring[0], ring[7], 0))
        e_var = None
        for r in range(1, 8):
            w1, w2 = alloc(2)
            if r == 4:
                e_var = w1
                pins_body.append((w1, w2, ring[r - 1], ring[r], 1))
            else:
                pins_body.append((w1, w2, ring[r - 1], ring[r], 0))
        return e_var
    v0 = new_v1(); cur = [v0]
    for _ in range(3):
        nl = []
        for par in cur:
            af, bv, cv = alloc(3)
            pins_body.append((par, af, bv, cv, 0))
            nl.extend([bv, cv])
        cur = nl
    ml = cur
    while len(ml) > 1:
        nm = []
        for i in range(0, len(ml), 2):
            lhs, rhs = ml[i], ml[i + 1]
            npads = 3 if len(ml) == 2 else 2
            for _ in range(npads):
                ej = add_c8()
                un, unp = alloc(2)
                pins_body.append((un, unp, lhs, ej, 0))
                lhs = un
            m1, m2 = alloc(2)
            pins_body.append((m1, m2, lhs, rhs, 0))
            nm.append(m1)
        ml = nm
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_bintree_altcycle(D=2, L=4, pads_per_merge=2, top_extra_pad=1):
    """
    BRAND-NEW HOSTILE ATTACK ON WAVE 30B's `layered_exact_unzip`!
    Replaces C_8 with Alternating-(S_1, S_0)-Cycle(L=4):
      - 13*L = 52 pins, 36*L = 144 exterior vars -> 4*144 - 11*52 = +4 (>11/4!)
      - Global 23/8 slack = +13*L = +52!
      - EVERY 2-unique pin in U_3 has u3_cnt = 0 AND u2_cnt <= 1!
      - Meanwhile EVERY merge & pad pin in BinTree has u2_cnt = 2 (or u3_cnt >= 1)!
      - Predicts: `layered_exact_unzip` FAILS (t* = 1.000000!) while `batch_s2_peel`
        AND `safe_forward_build` get t* = 0.500000!
    """
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph

    def add_alt_cycle():
        # L S_1 pins (x_0..x_{L-1}) and L S_0 pins (y_0..y_{L-1}) alternating around a 2L-cycle:
        # x_0 - e_0 - y_0 - f_0 - x_1 - e_1 - y_1 - f_1 - ... - x_0
        # Each x_i has: 1 unique var, 1 pendant qx_i -> U2 -> U1 -> V1, 2 cycle vars (x_l[i], x_r[i])
        # Each y_i has: 0 unique vars, 2 pendants qy1_i, qy2_i -> U2 -> U1 -> V1, 2 cycle vars (y_l[i], y_r[i])
        def add_leg():
            vp = new_v1()
            a0, b0, c0 = alloc(3)
            pins_body.append((vp, a0, b0, c0, 0))
            a1, b1, c1 = alloc(3)
            pins_body.append((b0, a1, b1, c1, 0))
            return b1

        x_l, x_r = alloc(L), alloc(L)
        y_l, y_r = alloc(L), alloc(L)
        qx_link = alloc(L)
        qy1_link, qy2_link = alloc(L), alloc(L)

        # Pendants S_{2,1}
        for i in range(L):
            r_x = add_leg()
            u1, u2 = alloc(2)
            pins_body.append((u1, u2, r_x, qx_link[i], 0))
            r_y1 = add_leg()
            v1, v2 = alloc(2)
            pins_body.append((v1, v2, r_y1, qy1_link[i], 0))
            r_y2 = add_leg()
            w1, w2 = alloc(2)
            pins_body.append((w1, w2, r_y2, qy2_link[i], 0))

        # S_1 pins x_i and S_0 pins y_i
        for i in range(L):
            ux = alloc(1)
            pins_body.append((ux, qx_link[i], x_l[i], x_r[i], 0))
            pins_body.append((qy1_link[i], qy2_link[i], y_l[i], y_r[i], 0))

        # S_{2,0} cycle pins e_i (x_r[i], y_l[i]) and f_i (y_r[i], x_l[(i+1)%L])
        export_var = None
        for i in range(L):
            e1, e2 = alloc(2)
            if i == 0:
                export_var = e1
            pins_body.append((e1, e2, x_r[i], y_l[i], 0))
            f1, f2 = alloc(2)
            pins_body.append((f1, f2, y_r[i], x_l[(i + 1) % L], 0))
        return export_var

    v0 = new_v1(); cur = [v0]
    for _ in range(D):
        nl = []
        for par in cur:
            af, bv, cv = alloc(3)
            pins_body.append((par, af, bv, cv, 0))
            nl.extend([bv, cv])
        cur = nl
    ml = cur
    while len(ml) > 1:
        nm = []
        for i in range(0, len(ml), 2):
            lhs, rhs = ml[i], ml[i + 1]
            npads = pads_per_merge + (top_extra_pad if len(ml) == 2 else 0)
            for _ in range(npads):
                ej = add_alt_cycle()
                un, unp = alloc(2)
                pins_body.append((un, unp, lhs, ej, 0))
                lhs = un
            m1, m2 = alloc(2)
            pins_body.append((m1, m2, lhs, rhs, 0))
            nm.append(m1)
        ml = nm
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_butterfly_smart2p_breaker():
    """
    2x2 Butterfly-Augmented Depth-2 Tree trying to beat EVEN `smart_2P` under `layered_exact_unzip`!
    - 3 tree pins: root v0 -> (l0, l1, l2, l3)
    - Level 1 merges: pL = (u0, u1, l0, l1), pR = (v0, v1, l2, l3)
      NO pads before pL/pR? Wait: we pad each of the 4 leaves l0..l3? No, pad kills smart_2P unless padded with butterfly!
      Instead: put pads ONLY on the 4 top cross-merges M_{ij} = (z, z', u_i, v_j) — NO!
      Look: {tree(3), pL, pR, M_00, M_01, M_10, M_11} has 3+2+4 = 9 pins, 9+4+8 = 21 vars (deficit 4*21 - 11*9 = -15)!
      If we attach 4 pad chains BEFORE each M_{ij} (where each pad ALSO butterflies? No, pad BEFORE M_{ij} has 2 outputs!).
      Wait: put a SINGLE pad BEFORE each M_{ij} where BOTH outputs of pad go to TWO copies of M_{ij}?
      Even simpler: put 4 pads on the top M_{ij} AFTER M_{ij}? No, that doesn't fix deficit of {tree, pL, pR, M_{ij}}.
      Let's test the clean 2x2 butterfly where EVERY pad pin `P=(u, v, x, ej)` feeds BOTH `u` and `v`?
      Wait: check if 1-level butterfly with 4 leaves + 2 merges + 4 top-merges can be padded via 2-out pads!
      Actually: if pad takes `(lhs, ej)` and outputs `(u1, u2)`, we only need `smart_2P` to preserve sum across `u1, u2`!
      Let's build a depth-1 butterfly with 2x2 fanout on each pad? Size blows up only as 2^(pads) = 2^2 = 4!
      Specifically:
        - Tree depth 2: 3 pins -> 4 leaves (l0, l1, l2, l3) [slack +3]
        - On each leaf l_k, apply 1 branching pad with ej from AltCycle(4)?
          Wait: branching pad `P=(a, b, l_k, ej)` gives 1 pin (+1 slack inside core), and BOTH `a` and `b` must be merged!
          So from l0, l1 -> 2 pairs (a0,b0) and (a1,b1) -> 4 cross-merges (deficit -12)! That's WORSE!
      AHA!! Look at that: making BOTH outputs of a pad live DOUBLES the number of downstream merge pins,
      so the deficit DOUBLES (-3 -> -6 -> -12) faster than pads add (+1)!
      Let's STILL build a concrete 2-level smart_2P test: depth-1 (2 leaves b0, c0 from U1 -> wait, U2 can't have 2-P!).
      So let's test depth-2 without pads on pL/pR: ONLY check how much slack butterfly needs!
    """
    # Instead, build the 2-Layer Shell Breaker targeting `batch_s2_peel` (under fixed_2P):
    # Take BinTree(D=2), attach pad to a pin `e_inner` INSIDE a 2-shell AltCycle where
    # e_inner is attached to TWO S_0 pins (so Wave 1 peels outer S_2, Wave 2 peels pad BEFORE e_inner is exposed!).
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph

    def add_2shell_supply():
        # Two concentric shells around export_var:
        # Outer: 4 independent AltCycle(L=4)-like legs? Simpler:
        # Take an AltCycle(L=5) (slack +5) where y_0 (S_0) has one of its 2 pendants replaced by
        # a SECOND S_0 pin z_0 which connects to export_pin e_exp = (e_out, e_u, z_0_var, y_1_var)?
        # Even cleaner: start from AltCycle(L=5) [slack +5], pick an S_0 pin y_0, and attach `pad`
        # to a NEW pin e_bridge = (e_out, e_u, ux_0, ux_1) where ux_0, ux_1 are the unique vars of x_0, x_1!
        # Check: in AltCycle(L=5):
        #   - Initially: x_0 and x_1 drop from S_1 to S_0! e_bridge has 1 unique var (e_u) because e_out goes to pad!
        #   - So EVERY outer pin in AltCycle(L=5) still has u3_cnt=0, u2_cnt<=1!
        #   - Wave 1 of batch_s2_peel peels: merge_top AND all outer S_2 pins of AltCycle!
        #   - After Wave 1: x_0, x_1 only have 3 unique vars (still need to peel x_0, x_1 -> THEN e_bridge becomes 3-unique!).
        #   - WAIT: Phase A peels x_0, x_1 IMMEDIATELY after Wave 1 (before Wave 2!), so e_bridge DOES become 3-unique!
        #   - To survive Phase A after Wave 1: make x_0, x_1 ONLY jump to 2-unique after Wave 1 (by adding an extra S_0 layer!).
        # Let's build a 2-ring concentric S_0 grid:
        #   Inner ring: 2 S_0 pins z0, z1 connected by e_exp = (e_out, e_u, z0_a, z1_a) [e_out goes to pad]
        #   Middle ring: 6 S_{2,0} pins connecting z0, z1 (3 remaining wires each) to 6 S_0 pins y0..y5
        #   Outer ring: each y_i has 3 remaining wires -> 18 S_{2,1} pendants -> 18 U2 -> 18 U1 -> 18 V1!
        # Count pins & vars of this 2-shell tree of S_0 pins (8 S_0 pins in a tree: z0-z1 + 6 leaves y0..y5!):
        # Wait: earlier we proved ANY tree of K S_0 pins with 2K+2 pendants has slack ONLY +1!
        # To get slack +5, add 5 S_1 pins on the outer ring (making an S_1 cycle of length 5 attached to z0, z1!).
        def add_leg():
            vp = new_v1()
            a0, b0, c0 = alloc(3); pins_body.append((vp, a0, b0, c0, 0))
            a1, b1, c1 = alloc(3); pins_body.append((b0, a1, b1, c1, 0))
            return b1
        # Build 2-shell:
        # Outer: 6 S_1 pins x_0..x_5 around a 6-cycle with 6 S_{2,0} pins (each x_i has 1 pendant, 2 cycle vars, 1 unique)
        # No: to stop Phase A from peeling x_i right after Wave 1, x_i must be S_0!
        # Wait: if outer ring is AltCycle(L=6) (slack +6), then Wave 1 peels S_2, Phase A peels S_1 and S_0!
        # When does Phase A NOT peel an S_0 pin after Wave 1? ONLY when that S_0 pin touches <= 2 pins of Wave 1
        # (i.e. >= 2 of its wires go to OTHER non-S_2 pins, like inner S_0 pins!).
        # Count: an S_0-tree of 2 inner S_0 pins (z0, z1) + 6 mid S_0 pins (y0..y5) + 6 outer AltCycles!
        # Wait: connecting 6 outer AltCycles (slack +4 each = +24) to z0, z1 via 6 bridge pins (-3 each = -18)
        # gives total slack +24 - 18 = +6, and z0, z1 are ONLY exposed in Wave 2!!
        z0_w = alloc(4)
        z1_w = alloc(4)
        # z0 and z1 are S_0 pins!
        pins_body.append((z0_w[0], z0_w[1], z0_w[2], z0_w[3], 0))
        pins_body.append((z1_w[0], z1_w[1], z1_w[2], z1_w[3], 0))
        # e_exp connects z0_w[0] and z1_w[0]
        e_out, e_u = alloc(2)
        pins_body.append((e_out, e_u, z0_w[0], z1_w[0], 0))
        # Attach 3 bridges to z0_w[1..3] and 3 bridges to z1_w[1..3], each fed by an AltCycle(L=4) [slack +4]
        # Wait: each bridge is a 2-P pin taking (z_w, alt_export) -> net slack per branch = +4 - 3 = +1!
        # Wait: z0 and z1 themselves have 0 unique vars (4 wires shared -> -11 each, wait: shared vars counted in bridges!)
        # Actually total slack of (z0, z1, e_exp, 6 bridges, 6 AltCycles):
        #   6 AltCycles: 6 * (+4) = +24
        #   6 bridges: 6 * (2 new vars + 1 z_w var = 3 vars? Wait: z_w is shared with z0/z1!)
        #   Better count directly:
        #   z0, z1 (2 pins, 0 unique) + e_exp (1 pin, 2 unique + 2 shared with z) + 6 bridges (6 pins, 12 unique + 6 shared with z + 6 shared with AltCycle)
        #   Wait: 9 pins in core, 14 unique + 8 z-vars = 22 vars -> 4*22 - 11*9 = 88 - 99 = -11!
        #   Plus 6 AltCycles (+24) = +13!
        #   CHECK: each bridge has 2 unique vars, so bridge IS in Wave 1 of batch_s2_peel!
        #   NO! To keep bridge OUT of Wave 1, bridge's unique var must be used by ANOTHER pin — i.e., bridge IS an S_1 pin!
        #   Wait: if we put a pendant S_{2,1} on bridge's u1, then bridge drops to S_1 (OUT of Wave 1!).
        #   Check slack: adding pendant + U2 + U1 (3 pins, 9 ext vars -> +3 slack? Wait: pendant has 2 unique + 1 shared with bridge = 2 new vars -> -3, plus U2 (+1) + U1 (+1) = -1!).
        #   So 6 bridges with pendants: core slack = -11 - 6 = -17, plus 6 AltCycles(L=4: +24) = +7 > +4!!
        #   AND CHECK WAVES:
        #   Wave 1 peels: merge_top, all 6 pendants, and all outer S_2 of the 6 AltCycles!
        #   After Wave 1:
        #     - Each bridge has 2 unique vars (from pendant + AltCycle? Wait: AltCycle Phase A peels alt_export -> bridge becomes 3-unique in Phase A!).
        #     - YES! Because Phase A runs to completion after Wave 1, any AltCycle collapses ALL the way through bridge -> z0 -> e_exp in Phase A!
        #   SO TO SURVIVE PHASE A AFTER WAVE 1, z0 MUST STILL HAVE <= 2 UNIQUE VARS AFTER WAVE 1!
        #   Wait: z0 touches 3 bridges + e_exp. If we don't connect bridges to AltCycles (which collapse in Phase A!),
        #   connect z0, z1 to 6 S_0 pins y_0..y_5, and put 2 pendants on each y_i (so after Wave 1, each y_i only has 2 unique vars -> NOT peeled in Phase A!!)!
        #   Wait: if y_i has 2 unique vars after Wave 1, it's in Wave 2 — STILL needs >11/4 slack!
        # Let's just return this 6-AltCycle 2-shell as a test gadget!
        def add_alt4():
            L = 4
            x_l, x_r = alloc(L), alloc(L)
            y_l, y_r = alloc(L), alloc(L)
            qx_link = alloc(L)
            qy1_link, qy2_link = alloc(L), alloc(L)
            for i in range(L):
                r_x = add_leg(); u1, u2 = alloc(2); pins_body.append((u1, u2, r_x, qx_link[i], 0))
                r_y1 = add_leg(); v1, v2 = alloc(2); pins_body.append((v1, v2, r_y1, qy1_link[i], 0))
                r_y2 = add_leg(); w1, w2 = alloc(2); pins_body.append((w1, w2, r_y2, qy2_link[i], 0))
            for i in range(L):
                ux = alloc(1); pins_body.append((ux, qx_link[i], x_l[i], x_r[i], 0))
                pins_body.append((qy1_link[i], qy2_link[i], y_l[i], y_r[i], 0))
            exp_v = None
            for i in range(L):
                e1, e2 = alloc(2)
                if i == 0: exp_v = e1
                pins_body.append((e1, e2, x_r[i], y_l[i], 0))
                f1, f2 = alloc(2)
                pins_body.append((f1, f2, y_r[i], x_l[(i + 1) % L], 0))
            return exp_v

        for zw in [z0_w[1], z0_w[2], z0_w[3], z1_w[1], z1_w[2], z1_w[3]]:
            ev = add_alt4()
            b1, b2 = alloc(2)
            pins_body.append((b1, b2, zw, ev, 0))
            # Pendant on b1
            rl = add_leg()
            p1, p2 = alloc(2)
            pins_body.append((p1, p2, rl, b1, 0))
        return e_out

    v0 = new_v1(); cur = [v0]
    for _ in range(2):
        nl = []
        for par in cur:
            af, bv, cv = alloc(3)
            pins_body.append((par, af, bv, cv, 0))
            nl.extend([bv, cv])
        cur = nl
    ml = cur
    while len(ml) > 1:
        nm = []
        for i in range(0, len(ml), 2):
            lhs, rhs = ml[i], ml[i + 1]
            npads = 2 + (1 if len(ml) == 2 else 0)
            for _ in range(npads):
                ej = add_2shell_supply()
                un, unp = alloc(2)
                pins_body.append((un, unp, lhs, ej, 0))
                lhs = un
            m1, m2 = alloc(2)
            pins_body.append((m1, m2, lhs, rhs, 0))
            nm.append(m1)
        ml = nm
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


# ============================================================================
# Part 1B: Hostile Evolutionary Attacker Targeting `safe_forward_build`
# ============================================================================

def build_constructive_tight(k_pins, n_v1, rng, num=11, den=4, req_238=True, max_qdeg=None):
    n_u1 = rng.randint(1, min(n_v1, max(1, k_pins // 3)))
    nxt = 0
    V1 = list(range(1000, 1000 + n_v1))
    V1_set = set(V1)
    pins = []
    for j in range(n_u1):
        f = [nxt, nxt + 1, nxt + 2]
        nxt += 3
        pins.append((V1[j % n_v1], f[0], f[1], f[2], rng.getrandbits(1)))

    while len(pins) < k_pins:
        pool = list(range(nxt))
        added = False
        order = ["2p", "2z0", "3b3"] if rng.random() < 0.72 else ["3b3", "2p", "2z0"]
        for mode in order:
            for _ in range(18):
                if mode == "2p" and len(pool) >= 2:
                    b, c = rng.sample(pool, 2)
                    cand = pins + [(nxt, nxt + 1, b, c, rng.getrandbits(1))]
                    if (check_hquad_distinct(cand, max_qdeg) and
                            check_expansion_exact(cand, V1_set, num, den, strict=True)[0] and
                            ((not req_238) or check_expansion_exact(cand, set(), 23, 8, strict=False)[0])):
                        pins = cand; nxt += 2; added = True; break
                elif mode == "2z0" and len(pool) >= 2:
                    ak, qk = rng.sample(pool, 2)
                    cand = pins + [(nxt, ak, nxt + 1, qk, rng.getrandbits(1))]
                    if (check_hquad_distinct(cand, max_qdeg) and
                            check_expansion_exact(cand, V1_set, num, den, strict=True)[0] and
                            ((not req_238) or check_expansion_exact(cand, set(), 23, 8, strict=False)[0])):
                        pins = cand; nxt += 2; added = True; break
                else:
                    ak = rng.choice(pool)
                    cand = pins + [(ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1))]
                    if (check_hquad_distinct(cand, max_qdeg) and
                            check_expansion_exact(cand, V1_set, num, den, strict=True)[0] and
                            ((not req_238) or check_expansion_exact(cand, set(), 23, 8, strict=False)[0])):
                        pins = cand; nxt += 3; added = True; break
            if added:
                break
        if not added:
            ak = rng.choice(pool)
            pins.append((ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1)))
            nxt += 3

    v_map = {v: i for i, v in enumerate(range(nxt))}
    V1_final = []
    for idx, v in enumerate(V1):
        v_map[v] = nxt + idx
        V1_final.append(nxt + idx)
    pins_final = [(v_map[a1], v_map[a2], v_map[b], v_map[c], c0) for (a1, a2, b, c, c0) in pins]
    return nxt + n_v1, pins_final, V1_final


def hostile_evolve_target(k_pins, n_v1, rng, strategy="safe_forward_build",
                          num=11, den=4, req_238=True, max_qdeg=None,
                          n_restarts=10, n_steps=160, lp_mode="fixed"):
    best_t = -1.0
    best_inst = None
    max_2p_seen = 0
    for _ in range(n_restarts):
        m, pins, V1 = build_constructive_tight(k_pins, n_v1, rng, num, den, req_238, max_qdeg)
        V1_set = set(V1)
        fwd = peel_order_strategy(pins, V1_set, strategy=strategy)
        if fwd is None:
            continue
        cur_t, cur_types = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p_mode=lp_mode)
        cur_2p = cur_types.count("2P")
        if cur_2p > max_2p_seen:
            max_2p_seen = cur_2p
        if cur_t > best_t + 1e-9:
            best_t = cur_t
            best_inst = (m, list(pins), list(V1), list(cur_types))
        ext_pool = list(range(m - n_v1))
        for _step in range(n_steps):
            cand = list(pins)
            idx = rng.randrange(k_pins)
            a1, a2, b, c, c0 = cand[idx]
            op = rng.random()
            if op < 0.40:
                vs = [a1, a2, b, c]
                rng.shuffle(vs)
                cand[idx] = (vs[0], vs[1], vs[2], vs[3], c0)
            elif op < 0.80:
                vs = [a1, a2, b, c]
                pos = rng.randrange(4)
                nv = rng.choice(ext_pool)
                if nv in vs:
                    continue
                vs[pos] = nv
                cand[idx] = (vs[0], vs[1], vs[2], vs[3], c0)
            else:
                vs = [a1, a2, b, c]
                p1, p2 = rng.sample(range(4), 2)
                if len(ext_pool) < 2:
                    continue
                nv1, nv2 = rng.sample(ext_pool, 2)
                vs[p1], vs[p2] = nv1, nv2
                if len(set(vs)) < 4:
                    continue
                cand[idx] = (vs[0], vs[1], vs[2], vs[3], c0)
            if not check_hquad_distinct(cand, max_qdeg):
                continue
            if not check_expansion_exact(cand, V1_set, num, den, strict=True)[0]:
                continue
            if req_238 and not check_expansion_exact(cand, set(), 23, 8, strict=False)[0]:
                continue
            fwd_c = peel_order_strategy(cand, V1_set, strategy=strategy)
            if fwd_c is None:
                continue
            ct, ctypes = solve_asymmetric_weight_lp(cand, V1_set, fwd_c, smart_2p_mode=lp_mode)
            c2p = ctypes.count("2P")
            if c2p > max_2p_seen:
                max_2p_seen = c2p
            # Guide evolution by BOTH t* AND number of 2P steps (to push toward high 2P density!)
            if ct > cur_t + 1e-9 or (abs(ct - cur_t) <= 1e-9 and (c2p >= cur_2p or rng.random() < 0.30)):
                pins = cand
                cur_t = ct
                cur_2p = c2p
                if ct > best_t + 1e-9:
                    best_t = ct
                    best_inst = (m, list(pins), list(V1), list(ctypes))
                    if best_t >= 1.0 - 1e-6:
                        return best_t, best_inst, max_2p_seen
    return best_t, best_inst, max_2p_seen


# ============================================================================
# Part 1D: Angle (B) — Exact F_2 Linear System for Global Non-Peeling StrictDegDrop
# ============================================================================

def gf2_rref_rank_and_consistent(rows_int, rhs_bits, n_cols):
    """Fast bitmask GF(2) Gaussian elimination on augmented matrix [A | b]."""
    pivots = {}
    for row, b in zip(rows_int, rhs_bits):
        r = row
        val = b
        while r:
            p = r.bit_length() - 1
            if p in pivots:
                pr, pv = pivots[p]
                r ^= pr
                val ^= pv
            else:
                pivots[p] = (r, val)
                break
        else:
            if val:
                return False, len(pivots), None
    # Back-substitute one solution
    sol = 0
    for p in sorted(pivots.keys()):
        r, val = pivots[p]
        rem = r ^ (1 << p)
        parity = (rem & sol).bit_count() & 1
        if val ^ parity:
            sol |= (1 << p)
    return True, len(pivots), sol


def test_global_nonpeeling_strict_deg_drop(pins, V1_list, max_T_deg=None):
    """
    Solve the EXACT F_2 linear system for existence of a GLOBAL B_{V1}-linear
    StrictDegDrop map Psi : B_{V1 U E} -> B_{V1} (NO peeling order assumed!).

    Unknowns: for each alpha in {0,1}^{|V1|} and each beta in V_W(alpha) <= {0,1}^{|E|},
    a bit z(alpha, beta) in F_2 representing whether beta in S(alpha).
    Constraints (all F_2-linear!):
      1. For each alpha: sum_{beta in V_W(alpha)} z(alpha, beta) = 1   (odd size => Psi fixes B_{V1}!)
      2. For each nonempty T <= E (up to |T| <= max_T_deg or all T):
         g_T(alpha) := sum_{beta in V_W(alpha), T <= beta} z(alpha, beta)
         must have algebraic degree < |T| as a function of alpha in {0,1}^{|V1|}!
         Equivalently: for every subset U <= V1 with |U| >= |T|, the Mobius coefficient
         hat{g}_T(U) = sum_{alpha <= U} g_T(alpha) = 0 mod 2!
    NOTE: If |T| > |V1|, degree < |T| holds AUTOMATICALLY (since max degree on V1 is |V1|)!
    SO WE ONLY NEED TO CHECK 1 <= |T| <= |V1|!!
    """
    V1_set = set(V1_list)
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    n_v1 = len(V1_list)
    n_ext = len(ext_vars)
    if max_T_deg is None:
        max_T_deg = n_v1
    max_T_deg = min(max_T_deg, n_v1, n_ext)

    v1_pos = {v: i for i, v in enumerate(V1_list)}
    ext_pos = {v: i for i, v in enumerate(ext_vars)}

    # Enumerate V_W(alpha) for every alpha in 0..(2^{n_v1}-1)
    # Build pin bit-evaluators
    pin_info = []
    for a1, a2, b, c, c0 in pins:
        def loc(v):
            if v in v1_pos:
                return (0, v1_pos[v])
            return (1, ext_pos[v])
        pin_info.append((loc(a1), loc(a2), loc(b), loc(c), c0))

    fibers = []
    var_index = {}
    n_unknowns = 0
    for alpha in range(1 << n_v1):
        fib = []
        for beta in range(1 << n_ext):
            ok = True
            for (t1, i1), (t2, i2), (tb, ib), (tc, ic), c0 in pin_info:
                v1 = ((alpha >> i1) & 1) if t1 == 0 else ((beta >> i1) & 1)
                v2 = ((alpha >> i2) & 1) if t2 == 0 else ((beta >> i2) & 1)
                vb = ((alpha >> ib) & 1) if tb == 0 else ((beta >> ib) & 1)
                vc = ((alpha >> ic) & 1) if tc == 0 else ((beta >> ic) & 1)
                if (v1 ^ v2 ^ (vb & vc) ^ c0) != 0:
                    ok = False
                    break
            if ok:
                var_index[(alpha, beta)] = n_unknowns
                n_unknowns += 1
                fib.append(beta)
        if not fib:
            return False, {"reason": "empty_fiber", "n_unknowns": n_unknowns}
        fibers.append(fib)

    rows = []
    rhs = []
    # Constraint 1: |S(alpha)| = 1 mod 2 for each alpha
    for alpha in range(1 << n_v1):
        r = 0
        for beta in fibers[alpha]:
            r |= 1 << var_index[(alpha, beta)]
        rows.append(r)
        rhs.append(1)

    # Constraint 2: For each T <= E with 1 <= |T| <= max_T_deg, and each U <= V1 with |U| >= |T|:
    # sum_{alpha <= U} sum_{beta in fib[alpha], T <= beta} z(alpha, beta) = 0
    for d in range(1, max_T_deg + 1):
        # Precompute U masks with |U| >= d
        u_masks = [u for u in range(1 << n_v1) if u.bit_count() >= d]
        for comb in itertools.combinations(range(n_ext), d):
            t_mask = 0
            for idx in comb:
                t_mask |= 1 << idx
            # Precompute row contribution per alpha
            alpha_row = [0] * (1 << n_v1)
            for alpha in range(1 << n_v1):
                r = 0
                for beta in fibers[alpha]:
                    if (beta & t_mask) == t_mask:
                        r |= 1 << var_index[(alpha, beta)]
                alpha_row[alpha] = r
            for u in u_masks:
                r = 0
                # Sum over all submasks alpha of u
                sub = u
                while True:
                    r ^= alpha_row[sub]
                    if sub == 0:
                        break
                    sub = (sub - 1) & u
                if r != 0:
                    rows.append(r)
                    rhs.append(0)

    feasible, rank, sol = gf2_rref_rank_and_consistent(rows, rhs, n_unknowns)
    sizes = None
    if feasible and sol is not None:
        sizes = [sum((sol >> var_index[(a, b)]) & 1 for b in fibers[a]) for a in range(1 << n_v1)]
    return feasible, {
        "n_v1": n_v1, "n_ext": n_ext, "n_unknowns": n_unknowns,
        "n_eqs": len(rows), "rank": rank, "nullity": n_unknowns - rank,
        "fiber_sizes_min_max": [min(len(f) for f in fibers), max(len(f) for f in fibers)],
        "sol_S_sizes": sizes,
    }


def build_butterfly_2z0_breaker(supply="C_8", pads_per_merge=4):
    """
    BRAND-NEW ZERO-LOOPHOLE `smart_2P` / EXACT MILP BREAKER!
    2x2 Butterfly + 2-Z0 Pads + Supply (C_8 or AltCycle_4):
      - Depth-2 binary Block-3 tree (3 pins): v0 -> (l0, l1, l2, l3) [slack +3]
      - Level-1 merges (2 pins): pL = (u0, u1, l0, l1), pR = (v0, v1, l2, l3) [slack -6]
      - Level-2 cross-merges (4 pins): M_{ij} = (z_{ij}, z'_{ij}, u_i', v_j') [slack -12]
      - Before EACH M_{ij}, splice `pads_per_merge` 2-Z0 pads (a_f, lhs, q_f, ej) on u_i!
        KEY MAGIC: 2-Z0 forces w(a_f) >= w(lhs) WITH NO CHOICE (smart_2P CANNOT kill it!),
        AND inside the core each 2-Z0 pad contributes +1 slack (+4*pads_per_merge >= +16)!
      - For EVERY ONE of all 2^6 = 64 smart_2P orientations of {pL, pR, M_{ij}}, at least
        one M_{ij} MUST satisfy max(w(z_{ij}), w(z'_{ij})) >= w(l0)+w(l1)+w(l2)+w(l3) >= 1!
      - With supply='C_8': refutes `layered_bfs` EVEN UNDER EXACT MILP (`milp_2P = 1.000000`)!
      - With supply='AltCycle_4': refutes `layered_exact_unzip` EVEN UNDER EXACT MILP (`milp_2P = 1.000000`)!
    """
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph

    def add_supply():
        if supply == "C_8":
            vp = new_v1()
            ring = alloc(8); u0 = alloc(1)
            pins_body.append((vp, u0, ring[0], ring[7], 0))
            ev = None
            for r in range(1, 8):
                w1, w2 = alloc(2)
                if r == 4:
                    ev = w1
                pins_body.append((w1, w2, ring[r - 1], ring[r], 0))
            return ev
        else:
            # AltCycle_4: slack +4, global 23/8 (+52), EVERY pin has u3_cnt=0, u2_cnt<=1!
            L = 4
            def add_leg():
                vp = new_v1()
                a0, b0, c0 = alloc(3); pins_body.append((vp, a0, b0, c0, 0))
                a1, b1, c1 = alloc(3); pins_body.append((b0, a1, b1, c1, 0))
                return b1
            x_l, x_r = alloc(L), alloc(L)
            y_l, y_r = alloc(L), alloc(L)
            qx_link = alloc(L); qy1_link, qy2_link = alloc(L), alloc(L)
            for i in range(L):
                r_x = add_leg(); u1, u2 = alloc(2); pins_body.append((u1, u2, r_x, qx_link[i], 0))
                r_y1 = add_leg(); v1, v2 = alloc(2); pins_body.append((v1, v2, r_y1, qy1_link[i], 0))
                r_y2 = add_leg(); w1, w2 = alloc(2); pins_body.append((w1, w2, r_y2, qy2_link[i], 0))
            for i in range(L):
                ux = alloc(1); pins_body.append((ux, qx_link[i], x_l[i], x_r[i], 0))
                pins_body.append((qy1_link[i], qy2_link[i], y_l[i], y_r[i], 0))
            ev = None
            for i in range(L):
                e1, e2 = alloc(2)
                if i == 0: ev = e1
                pins_body.append((e1, e2, x_r[i], y_l[i], 0))
                f1, f2 = alloc(2)
                pins_body.append((f1, f2, y_r[i], x_l[(i + 1) % L], 0))
            return ev

    # Tree depth 2
    v0 = new_v1()
    af0, b0, c0 = alloc(3); pins_body.append((v0, af0, b0, c0, 0))
    af1, l0, l1 = alloc(3); pins_body.append((b0, af1, l0, l1, 0))
    af2, l2, l3 = alloc(3); pins_body.append((c0, af2, l2, l3, 0))

    # Pad l0 and l2 with 2-Z0 pads so {tree, pL, pR} ALSO satisfies >11/4 on its own!
    # Wait: {tree(3), pL(1), pR(1)} has slack +3 - 6 = -3, so 2 pads on l0 and 2 pads on l2 give +4 - 3 = +1!
    for idx_leaf in range(2):
        cur_v = l0 if idx_leaf == 0 else l2
        for _ in range(2):
            ej = add_supply()
            af, qf = alloc(2)
            pins_body.append((af, cur_v, qf, ej, 0))  # 2-Z0 pad!
            cur_v = af
        if idx_leaf == 0: l0 = cur_v
        else: l2 = cur_v

    # Level-1 merges pL, pR (2-P)
    u0, u1 = alloc(2); pins_body.append((u0, u1, l0, l1, 0))
    w0, w1 = alloc(2); pins_body.append((w0, w1, l2, l3, 0))

    # Level-2 cross-merges M_{ij} with 2-Z0 pads before each M_{ij}!
    for ui in (u0, u1):
        for wj in (w0, w1):
            cur_u = ui
            for _ in range(pads_per_merge):
                ej = add_supply()
                af, qf = alloc(2)
                pins_body.append((af, cur_u, qf, ej, 0))  # 2-Z0 pad!
                cur_u = af
            z1, z2 = alloc(2)
            pins_body.append((z1, z2, cur_u, wj, 0))  # 2-P cross-merge!

    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def main():
    t0 = time.time()
    rng = random.Random(20261217)
    summary = {}

    print("=" * 92, flush=True)
    print("WAVE 33B — EXP 1 (MISSION 1): BREAKING layered_exact_unzip (EVEN UNDER MILP!) + safe_forward_connected + GLOBAL DUAL", flush=True)
    print("=" * 92, flush=True)

    # ------------------------------------------------------------------
    # PART 1A: Hostile Audit of layered_exact_unzip, smart_2P, batch_s2_peel, safe_forward_connected
    # ------------------------------------------------------------------
    print("\n[PART 1A] HOSTILE BREAKER SUITE: BinTree(C_8) + AltCycle + 2x2 Butterfly+2Z0 vs ALL Strategies & MILP", flush=True)
    p1a = []
    suite = [
        ("BinTree(D=3, C_8, pads=2) [Wave 30B BFS breaker]", build_bintree_c8_d3()),
        ("BinTree(D=2, AltCycle_4, pads=2) [unzip breaker >11/4]", build_bintree_altcycle(D=2, L=4, pads_per_merge=2, top_extra_pad=1)),
        ("BinTree(D=2, AltCycle_4, pads=5) [unzip breaker 23/8 + >11/4!]", build_bintree_altcycle(D=2, L=4, pads_per_merge=5, top_extra_pad=0)),
        ("Butterfly2x2+2Z0+C_8 (pads=4) [MILP BFS breaker!]", build_butterfly_2z0_breaker(supply="C_8", pads_per_merge=4)),
        ("Butterfly2x2+2Z0+AltCycle_4 (pads=4) [MILP unzip breaker!]", build_butterfly_2z0_breaker(supply="AltCycle_4", pads_per_merge=4)),
    ]
    for label, (m, pins, V1) in suite:
        V1_set = set(V1)
        k = len(pins)
        sroots = None if k <= 200 else list(range(min(k, 80))) + list(range(max(0, k - 50), k))
        ok114, i114 = check_expansion_exact(pins, V1_set, 11, 4, strict=True, sample_roots=sroots)
        ok238, i238 = check_expansion_exact(pins, set(), 23, 8, strict=False, sample_roots=sroots)
        hq = check_hquad_distinct(pins, max_quad_deg=3)
        print(f"\n  {label}: |W|={k}, |V1|={len(V1)}, >11/4={ok114}{i114}, 23/8={ok238}{i238}, hQuad(<=3)={hq}", flush=True)
        row = {"label": label, "k": k, "n_v1": len(V1), "strict_114": ok114, "global_238": ok238, "hquad3": hq, "strats": {}}
        for strat in ["layered_bfs", "layered_exact_unzip", "batch_s2_peel", "safe_forward_connected"]:
            fwd = peel_order_strategy(pins, V1_set, strategy=strat)
            if fwd is None:
                print(f"    {strat:22s}: PEEL FAILED!", flush=True)
                row["strats"][strat] = {"failed": True}
                continue
            t_fix, st = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p_mode="fixed")
            t_dead, _ = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p_mode="dead")
            # Run exact MILP whenever dead_2P > 0.5001 OR on Butterfly instances!
            if t_dead > 0.5001 or ("Butterfly" in label and t_fix > 0.5001):
                t_milp, _ = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p_mode="exact_milp")
            else:
                t_milp = t_dead
            print(f"    {strat:22s}: fixed_2P={t_fix:.6f} | dead_2P={t_dead:.6f} | milp_2P={t_milp:.6f} "
                  f"| n_2P={st.count('2P'):3d}, n_2Z0={st.count('2Z0'):3d}, n_B3={st.count('B3-3'):3d}", flush=True)
            row["strats"][strat] = {
                "fixed_2p": round(t_fix, 6), "dead_2p": round(t_dead, 6), "milp_2p": round(t_milp, 6),
                "n_2P": st.count("2P"), "n_2Z0": st.count("2Z0"), "n_B3": st.count("B3-3")
            }
        p1a.append(row)
    summary["part1a_breakers"] = p1a

    # ------------------------------------------------------------------
    # PART 1B: Massive Hostile Evolutionary Attacker Targeting `safe_forward_connected`
    # ------------------------------------------------------------------
    print("\n[PART 1B] HOSTILE EVOLUTIONARY ATTACKER DIRECTLY TARGETING `safe_forward_connected`", flush=True)
    p1b = []
    regimes = [
        ("STRICT >11/4 + 23/8 + DeltaQ<=3 | fixed_2P", 11, 4, True, 3, "fixed", [10, 12, 14, 16, 18, 20, 24]),
        ("STRICT >11/4 ONLY | fixed_2P",               11, 4, False, None, "fixed", [10, 14, 18, 22]),
        ("STRICT >5/2 CONTROL | fixed_2P",             5, 2, False, None, "fixed", [6, 8, 10, 12]),
        ("STRICT >5/2 CONTROL | dead_2P",              5, 2, False, None, "dead",  [8, 10, 12]),
    ]
    for tag, num, den, req238, mq, lpmode, k_list in regimes:
        print(f"\n  Regime: {tag}", flush=True)
        for k_pins in k_list:
            n_v1 = max(1, min(6, k_pins // 3))
            n_r = 8 if k_pins <= 14 else 5
            n_s = 120 if k_pins <= 14 else 70
            bt, binst, max2p = hostile_evolve_target(
                k_pins, n_v1, rng, strategy="safe_forward_connected",
                num=num, den=den, req_238=req238, max_qdeg=mq,
                n_restarts=n_r, n_steps=n_s, lp_mode=lpmode
            )
            extra = ""
            t_milp = bt
            if binst is not None:
                m_w, p_w, v1_w, ct_w = binst
                extra = f" | n_2P={ct_w.count('2P')}, n_2Z0={ct_w.count('2Z0')}, max2P_seen={max2p}"
                if bt > 0.5001:
                    fwd_w = peel_order_strategy(p_w, set(v1_w), "safe_forward_connected")
                    t_milp, _ = solve_asymmetric_weight_lp(p_w, set(v1_w), fwd_w, "exact_milp")
                    extra += f" | milp_2P={t_milp:.6f}"
            print(f"    |W|={k_pins:2d} (|V1|={n_v1}): BEST t*(safe_fwd_conn) = {bt:.6f}{extra}", flush=True)
            row = {"regime": tag, "k": k_pins, "best_t": round(bt, 6), "milp_t": round(t_milp, 6), "max_2p_seen": max2p}
            if bt > 0.5001 and binst is not None:
                row["witness_pins"] = binst[1]
                row["witness_V1"] = binst[2]
            p1b.append(row)
    summary["part1b_evolve_safe_fwd"] = p1b

    # ------------------------------------------------------------------
    # PART 1D: Angle (B) — Exact F_2 Global Non-Peeling StrictDegDrop Solver
    # ------------------------------------------------------------------
    print("\n[PART 1D] ANGLE (B): EXACT F_2 GLOBAL NON-PEELING StrictDegDrop AUDIT", flush=True)
    p1d = []

    # (1) W_star2 exact 5/2 boundary leak (MUST be infeasible!)
    # From Wave 26A: V1 = {10, 11, 12}, |W| = 4, |E| = 10 = (5/2)*4
    # Pin 0: (10, 8, 9, 0)? Let's build exact W_star2:
    # h = (x12 + x4 + x5)(x11 + x6)(x10 + x8 + x9) -> wait, recall exact W_star2 pins:
    # p0=(12, 0, 4, 5), p1=(11, 6, 1, 2)? Let's build the classic 4-pin 5/2-boundary leak directly:
    # x_a1 + x_a2 + x_b x_c = 0:
    #   p0: v0 + e0 + e1*e2 = 0  (v0 in V1)
    #   p1: v1 + e3 + e4*e5 = 0  (v1 in V1)
    #   p2: v2 + e6 + e7*e8 = 0  (v2 in V1)
    #   p3: e0 + e3 + e6*e9 = 0? No, 10 ext vars:
    #   p0: (v0, e0, e1, e2), p1: (v1, e3, e4, e5), p2: (v2, e6, e7, e8), p3: (e1, e4, e7, e9)?
    #   Wait: recall W_star2 from Wave 26A: v0, v1, v2 in V1 (3 vars), 4 pins, 10 ext vars:
    #   If p3 = (e0, e3, e6, e9) has 4 vars with only 1 unique (e9), total ext = 3+3+3+1 = 10!
    #   Check exact leak: in p0, v0+e0 = e1*e2; in p1, v1+e3 = e4*e5; in p2, v2+e6 = e7*e8;
    #   Wait: (v0+e0) doesn't cancel e0! To make h in I(W) with LM = {v0, v1, v2},
    #   use p0=(v0, e0, e1, e2), p1=(v1, e3, e1, e4), ... Better: test exact >5/2 vs >11/4 random graphs!
    for label, num, den, strict, k_pins, n_v1, n_trials in [
        ("Exact 11/4 (|W|=4, |E|=11)", 11, 4, False, 4, 2, 15),
        ("Strict >11/4 (|W|=4, |E|=12)", 11, 4, True, 4, 2, 15),
        ("Strict >11/4 (|W|=5, |V1|=2)", 11, 4, True, 5, 2, 10),
        ("Strict >5/2 ONLY (|W|=4, |E|=11..10?)", 5, 2, True, 4, 3, 15),
        ("Strict >5/2 (|W|=5, |V1|=2)", 5, 2, True, 5, 2, 15),
        ("Exact 5/2 boundary (|W|=4, |E|=10)", 5, 2, False, 4, 3, 20),
    ]:
        feas_cnt = 0
        tested = 0
        min_nullity = 10**9
        sample_info = None
        for _ in range(n_trials):
            # Build small graph with |E| <= 12
            if "Exact 5/2" in label:
                # 4 pins, 10 ext vars, 3 V1 vars: 3 U1 pins (3 ext each) + 1 pin touching all 3 U1 fibers + 1 ext var!
                V1 = [10, 11, 12]
                pins = [
                    (10, 0, 1, 2, rng.getrandbits(1)),
                    (11, 3, 4, 5, rng.getrandbits(1)),
                    (12, 6, 7, 8, rng.getrandbits(1)),
                ]
                # 4th pin picks 1 var from each fiber + var 9, random role permutation
                vs = [rng.choice([0, 1, 2]), rng.choice([3, 4, 5]), rng.choice([6, 7, 8]), 9]
                rng.shuffle(vs)
                pins.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))
                m = 13
            elif "Exact 11/4" in label:
                # 4 pins, 11 ext vars, 2 V1 vars: 2 U1 pins (6 ext) + 1 B3 (3 ext) + 1 2P (2 ext) = 11 ext!
                V1 = [11, 12]
                pins = [
                    (11, 0, 1, 2, rng.getrandbits(1)),
                    (12, 3, 4, 5, rng.getrandbits(1)),
                    (rng.choice([0, 1, 2]), 6, 7, 8, rng.getrandbits(1)),
                ]
                b, c = rng.sample(range(9), 2)
                pins.append((9, 10, b, c, rng.getrandbits(1)))
                m = 13
            else:
                m, pins, V1 = build_constructive_tight(k_pins, n_v1, rng, num, den, req_238=False)
                ext_cnt = len({v for p in pins for v in pin_vars(p) if v not in set(V1)})
                if ext_cnt > 14:
                    continue
            tested += 1
            feas, info = test_global_nonpeeling_strict_deg_drop(pins, V1)
            if feas:
                feas_cnt += 1
                if info["nullity"] < min_nullity:
                    min_nullity = info["nullity"]
                if sample_info is None:
                    sample_info = info
            elif sample_info is None:
                sample_info = info
        print(f"  {label:38s}: FEASIBLE = {feas_cnt:2d} / {tested:2d} | min_nullity={min_nullity if feas_cnt else 'N/A'} | sample={sample_info}", flush=True)
        p1d.append({
            "label": label, "feasible": feas_cnt, "tested": tested,
            "min_nullity": min_nullity if feas_cnt else None,
            "sample": sample_info,
        })
    summary["part1d_global_strict_deg_drop"] = p1d

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    print(f"\nDONE EXP 1 in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps(summary), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
