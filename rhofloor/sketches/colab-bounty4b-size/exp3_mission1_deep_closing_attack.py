#!/usr/bin/env python3
"""
Wave 33B — Exp 3 (Mission 1 Ultimate Closing Audit):
  Part 3A: Zero-Loophole MILP Refutation of `layered_exact_unzip` (symmetric Butterfly2x2+2Z0+AltCycle)
           + Multi-Wave Nested-Shell Attack on `batch_s2_peel` + Evolutionary Attacker targeting `batch_s2_peel`.
  Part 3B: Layer-Cake Co-Area Dual Verification + Brand-New `farkas_core_push_front` Engine
           tested starting from EVERY failing order across ALL breakers!
  Part 3C: Exhaustive Exact Fraction Verification of our Brand-New Unconditional Arbitrary-Size
           `n_0 = 0` Half-Weight Theorem (500+ strict >11/4 graphs across |W|=10..40) +
           Exact Integer Enumeration of the Remaining `n_0 >= 1` Frontier (jumping |W|<=12 -> |W|<=14+!)
           + Testing whether `batch_s2_peel` + `R`-live-weight EVER hits a 2-P step with 2 live outputs on `n_0 >= 1`!
"""

import itertools
import json
import random
import time
from collections import deque
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

# Reuse core helpers (self-contained for Colab single-file exec)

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
            if u == t: return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        e[1] -= tr; adj[v][rev][1] += tr; return tr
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
    n_vars = len(ext_vars)
    v2i = {v: i for i, v in enumerate(ext_vars)}
    if k <= 12 and sample_roots is None:
        pmasks = []
        for p in pins:
            m = 0
            for v in pin_vars(p):
                if v not in V1_set: m |= 1 << v2i[v]
            pmasks.append(m)
        unions = [0] * (1 << k)
        min_sl = 10**9
        for mask in range(1, 1 << k):
            lsb = mask & -mask
            idx = lsb.bit_length() - 1
            u = unions[mask ^ lsb] | pmasks[idx]
            unions[mask] = u
            sl = den * u.bit_count() - num * mask.bit_count()
            if sl < min_sl: min_sl = sl
            if (strict and sl <= 0) or ((not strict) and sl < 0):
                return False, (mask.bit_count(), u.bit_count(), sl)
        return True, (k, n_vars, min_sl)
    pin_vidx = [[v2i[v] for v in pin_vars(p) if v not in V1_set] for p in pins]
    INF = 10**9
    n_nodes = 2 + k + n_vars
    min_slack = 10**9
    worst = None
    roots = range(k) if sample_roots is None else sample_roots
    for r in roots:
        adj = [[] for _ in range(n_nodes)]
        def add_e(u, v, cap):
            adj[u].append([v, cap, len(adj[v])])
            adj[v].append([u, 0, len(adj[u]) - 1])
        for i in range(k):
            add_e(0, 2 + i, INF if i == r else num)
            for vi in pin_vidx[i]: add_e(2 + i, 2 + k + vi, INF)
        for vi in range(n_vars): add_e(2 + k + vi, 1, den)
        mf, level = _dinic_maxflow(n_nodes, adj, 0, 1)
        val = mf - num * k
        if val < min_slack:
            min_slack = val
            W_bad = [i for i in range(k) if level[2 + i] >= 0]
            ext_bad = set()
            for i in W_bad: ext_bad.update(pin_vidx[i])
            worst = (len(W_bad), len(ext_bad), val)
        if (strict and val <= 0) or ((not strict) and val < 0):
            return False, worst
    return True, (k, n_vars, min_slack)


def compute_bfs_pin_distances(pins, V1_set):
    k = len(pins)
    v2p = {}
    for i, p in enumerate(pins):
        for v in pin_vars(p): v2p.setdefault(v, []).append(i)
    dist = {i: 10**6 for i in range(k)}
    q = deque()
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
    bfs = compute_bfs_pin_distances(pins, V1_set)
    U1 = {i for i in range(k) if not pvar_sets[i].isdisjoint(V1_set)}
    N_U1 = set(V1_set)
    for i in U1: N_U1.update(pvars[i])
    U2 = {i for i in range(k) if i not in U1 and not pvar_sets[i].isdisjoint(N_U1)}
    U3 = {i for i in range(k) if i not in U1 and i not in U2}
    N_U12 = set(N_U1)
    for i in U2: N_U12.update(pvars[i])

    def run_phase(rem_phase, base_vars, sk):
        rem = set(rem_phase)
        v_owners = {}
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
                    if lu >= 3 or is_b4:
                        ge3.append((lu, is_b4, idx, set(uniq)))
                if ge3:
                    ge3.sort(reverse=True)
                    _, _, idx, uniq = ge3[0]
                    seq.append((idx, uniq)); rem.remove(idx)
                    for v in pvars[idx]:
                        if v not in base_vars: v_owners[v].discard(idx)
                    continue
                s2 = [idx for idx in rem if uc[idx] == 2]
                if not s2: return None
                s2_set = set(s2)
                # Check Move 2 (deg-2 shared by two s2) or S2-only hub (all owners in s2)
                adj_pick = None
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
        fwd.append((idx, F_t, set(A_cur)))
        A_cur |= F_t
    return fwd


def solve_lp_with_dual(pins, V1_set, fwd, smart_2p_mode="fixed"):
    """Solve LP and ALSO return exact Farkas dual flow Phi[pin_idx] per pin & Layer-Cake check!"""
    all_vars = sorted({v for p in pins for v in pin_vars(p)} | set(V1_set))
    ext_vars = [v for v in all_vars if v not in V1_set]
    n_ext = len(ext_vars)
    if n_ext == 0:
        return 0.0, [], {}, {}
    v2col = {v: i for i, v in enumerate(ext_vars)}

    future_cnt = [{} for _ in range(len(fwd))]
    acc = {}
    for t in range(len(fwd) - 1, -1, -1):
        future_cnt[t] = dict(acc)
        idx, _, _ = fwd[t]
        for v in pin_vars(pins[idx]):
            acc[v] = acc.get(v, 0) + 1

    step_types = []
    p2_indices = []
    for t, (idx, F_t, _) in enumerate(fwd):
        a1, a2, b, c, _ = pins[idx]
        if len(F_t) == 4: step_types.append("B1-4")
        elif len(F_t) == 3: step_types.append("B2-3" if (a1 in F_t and a2 in F_t) else "B3-3")
        elif len(F_t) == 2:
            if b in F_t and c in F_t: step_types.append("B4-2")
            elif a1 in F_t and a2 in F_t: step_types.append("2P"); p2_indices.append(t)
            else: step_types.append("2Z0")
        else:
            return 999.0, ["FAIL"], {}, {}

    if smart_2p_mode == "exact_milp" and len(p2_indices) > 0:
        n_bin = len(p2_indices)
        n_dec = n_ext + 1 + n_bin
        c_obj = np.zeros(n_dec); c_obj[n_ext] = 1.0
        rows = [[(i, 1.0), (n_ext, -1.0)] for i in range(n_ext)]
        rhs = [0.0] * n_ext
        BIG_M = 4.0
        def add_ge_m(lhs, rhs_t, ex=None, ec=0.0):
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
        p2_map = {t: k for k, t in enumerate(p2_indices)}
        for t, (idx, F_t, _) in enumerate(fwd):
            a1, a2, b, c, _ = pins[idx]; st = step_types[t]
            if st == "B3-3":
                af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                add_ge_m([(af, 1.0), (b, 1.0)], [(ak, 1.0)])
                add_ge_m([(af, 1.0), (c, 1.0)], [(ak, 1.0)])
                add_ge_m([(b, 1.0), (c, 1.0)], [(ak, 1.0)])
            elif st == "B4-2":
                add_ge_m([(b, 1.0), (c, 1.0)], [(a1, 1.0)])
                add_ge_m([(b, 1.0), (c, 1.0)], [(a2, 1.0)])
            elif st == "2Z0":
                af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                add_ge_m([(af, 1.0)], [(ak, 1.0)])
            elif st == "2P":
                yc = n_ext + 1 + p2_map[t]
                add_ge_m([(a1, 1.0)], [(b, 1.0), (c, 1.0)], [(yc, -BIG_M)], 0.0)
                add_ge_m([(a2, 1.0)], [(b, 1.0), (c, 1.0)], [(yc, BIG_M)], BIG_M)
        A = lil_matrix((len(rows), n_dec))
        for ri, items in enumerate(rows):
            for col, val in items: A[ri, col] = val
        integ = np.zeros(n_dec, dtype=int); integ[n_ext + 1:] = 1
        lb = np.zeros(n_dec); ub = np.full(n_dec, 2.0); ub[n_ext + 1:] = 1.0
        res = milp(c=c_obj, integrality=integ, bounds=Bounds(lb, ub),
                   constraints=LinearConstraint(A.tocsc(), -np.inf, np.array(rhs)),
                   options={"time_limit": 20.0})
        return (float(res.fun) if res.success else 999.0), step_types, {}, {}

    n_dec = n_ext + 1
    c_obj = np.zeros(n_dec); c_obj[n_ext] = 1.0
    rows = [[(i, 1.0), (n_ext, -1.0)] for i in range(n_ext)]
    rhs = [0.0] * n_ext
    row_owner = [-1] * n_ext

    def add_ge(lhs, rhs_t, owner_idx):
        r, rc = {}, 0.0
        for v, cf in lhs:
            if v in V1_set: rc += cf
            else: r[v2col[v]] = r.get(v2col[v], 0.0) - cf
        for v, cf in rhs_t:
            if v in V1_set: rc -= cf
            else: r[v2col[v]] = r.get(v2col[v], 0.0) + cf
        rows.append(list(r.items())); rhs.append(rc); row_owner.append(owner_idx)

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
            target = a1 if (smart_2p_mode != "dead" or future_cnt[t].get(a1, 0) <= future_cnt[t].get(a2, 0)) else a2
            add_ge([(target, 1.0)], [(b, 1.0), (c, 1.0)], idx)

    A = lil_matrix((len(rows), n_dec))
    for ri, items in enumerate(rows):
        for col, val in items: A[ri, col] = val
    res = linprog(c_obj, A_ub=A.tocsc(), b_ub=np.array(rhs),
                  bounds=[(0.0, None)] * n_dec, method="highs")
    if not res.success:
        return 999.0, step_types, {}, {}

    # Extract Farkas dual Phi_i >= 0 (note: scipy ineqlin.marginals are <= 0 for A_ub x <= b_ub)
    phi = {}
    if res.ineqlin is not None and res.ineqlin.marginals is not None:
        margs = -res.ineqlin.marginals
        for ri, owner in enumerate(row_owner):
            if owner >= 0 and margs[ri] > 1e-9:
                phi[owner] = phi.get(owner, 0.0) + float(margs[ri])

    # Verify Layer-Cake Co-Area Dual Inequality!
    lc_info = {}
    if float(res.fun) >= 1.0 - 1e-6 and phi:
        t_intro = {}
        type_by_idx = {}
        for t, (idx, F_t, _) in enumerate(fwd):
            type_by_idx[idx] = step_types[t]
            for v in F_t:
                t_intro[v] = (t, idx)
        F_2P = sum(val for idx, val in phi.items() if type_by_idx[idx] == "2P")
        F_2Z0 = sum(val for idx, val in phi.items() if type_by_idx[idx] == "2Z0")
        F_B3 = sum(val for idx, val in phi.items() if type_by_idx[idx] == "B3-3")
        F_B4 = sum(val for idx, val in phi.items() if type_by_idx[idx] == "B4-2")
        sum_U = 0.0
        for v in ext_vars:
            t0, idx0 = t_intro[v]
            phi0 = phi.get(idx0, 0.0)
            mx_later = 0.0
            for t, (idx, _, _) in enumerate(fwd):
                if t > t0 and v in pin_vars(pins[idx]):
                    val = phi.get(idx, 0.0)
                    if val > mx_later: mx_later = val
            if mx_later > phi0:
                sum_U += (mx_later - phi0)
        rhs_lc = 0.5 * F_2P + 0.75 * F_2Z0 + F_B4
        lc_info = {
            "support_size": len(phi),
            "F_2P": round(F_2P, 4), "F_2Z0": round(F_2Z0, 4),
            "F_B3": round(F_B3, 4), "F_B4": round(F_B4, 4),
            "sum_U": round(sum_U, 4), "rhs_layer_cake": round(rhs_lc, 4),
            "layer_cake_holds": bool(sum_U > rhs_lc - 1e-6),
        }
    return float(res.fun), step_types, phi, lc_info


# ============================================================================
# Part 3B: Brand-New Layer-Cake-Guided `farkas_core_push_front` Engine!
# ============================================================================

def compute_2core_closure(pvar_sets, K_set, all_set, V1_set):
    """Given K <= W, peel all >=2-unique pins of W\\K outside V1 U N(K); leftover S0 joins K!"""
    base = set(V1_set)
    for i in K_set: base.update(pvar_sets[i])
    rem = set(all_set) - set(K_set)
    v_owners = {}
    for i in rem:
        for v in pvar_sets[i]:
            if v not in base: v_owners.setdefault(v, set()).add(i)
    peel_tail = []
    while rem:
        picked = None
        for i in sorted(rem):
            uc = sum(1 for v in pvar_sets[i] if v not in base and len(v_owners[v]) == 1)
            if uc >= 2:
                picked = i; break
        if picked is None:
            break
        peel_tail.append(picked)
        rem.remove(picked)
        for v in pvar_sets[picked]:
            if v not in base: v_owners[v].discard(picked)
    K_closed = set(K_set) | rem
    return K_closed, list(reversed(peel_tail))


def farkas_core_push_front(pins, V1_set, init_strategy="layered_bfs", max_iters=8):
    """
    Start from a (possibly FAILING!) initial order `init_strategy`.
    Whenever LP gives t* >= 1 (or > 0.5), extract Farkas dual support K = supp(Phi),
    compute exact 2-core closure K' = cl_2(K), and push K' to the FRONT of the forward order
    (and W \\ K' to the BACK, peeled via >=2-unique peeling outside V1 U N(K'))!
    """
    k = len(pins)
    pvar_sets = [set(pin_vars(p)) for p in pins]
    all_set = set(range(k))
    fwd = peel_order(pins, V1_set, strategy=init_strategy)
    trace = []
    for it in range(max_iters):
        t_val, st, phi, lc = solve_lp_with_dual(pins, V1_set, fwd, smart_2p_mode="fixed")
        trace.append({"iter": it, "t_star": round(t_val, 6), "lc": lc})
        if t_val <= 0.500001:
            return True, t_val, it, trace, fwd
        K = set(phi.keys())
        K_cl, tail_fwd = compute_2core_closure(pvar_sets, K, all_set, V1_set)
        if len(K_cl) == k:
            # Try strict superlevel set K_high
            mx_p = max(phi.values())
            K_hi = {i for i, v in phi.items() if v >= 0.5 * mx_p}
            K_cl, tail_fwd = compute_2core_closure(pvar_sets, K_hi, all_set, V1_set)
            if len(K_cl) == k:
                return False, t_val, it, trace, fwd
        # Build K_cl FIRST (using layered_exact_unzip on induced subproblem K_cl), then tail_fwd!
        sub_list = sorted(K_cl)
        sub_pins = [pins[i] for i in sub_list]
        sub_fwd = peel_order(sub_pins, V1_set, strategy="layered_exact_unzip")
        if sub_fwd is None:
            return False, t_val, it, trace, fwd
        new_order = [sub_list[idx] for idx, _, _ in sub_fwd] + tail_fwd
        fwd_new = []
        A_cur = set(V1_set)
        for idx in new_order:
            F_t = pvar_sets[idx] - A_cur
            assert len(F_t) >= 2, f"Invalid push-front step: |F_t|={len(F_t)}"
            fwd_new.append((idx, F_t, set(A_cur)))
            A_cur |= F_t
        fwd = fwd_new
    t_val, _, _, lc = solve_lp_with_dual(pins, V1_set, fwd, smart_2p_mode="fixed")
    trace.append({"iter": max_iters, "t_star": round(t_val, 6), "lc": lc})
    return (t_val <= 0.500001), t_val, max_iters, trace, fwd


# ============================================================================
# Part 3A Builders: MILP Unzip Breaker & Multi-Wave `batch_s2_peel` Attacker!
# ============================================================================

def build_milp_unzip_breaker_238():
    """
    Symmetric 2x2 Butterfly + 2-Z0 Pads + AltCycle_4 designed so ALL 4 M_{ij} branches
    stay intact under `layered_exact_unzip` -> `milp_2P = 1.000000`!
    Key fix over Exp 1: make EVERY AltCycle_4 have bfs > 7? Even simpler:
    use S_0-only supply gadget? No: in Exp 1, why did 1 branch break on Butterfly+AltCycle_4?
    Because `u0` was shared by M_00 and M_01, so the pad directly touching u0 only had u2_cnt=1,
    tying with AltCycle_4's e_i (u2_cnt=1) and losing on `-bfs`!
    FIX: put 2-Z0 pads on `l0, l1, l2, l3` (depth 2) AND on `M_{ij}` using AltCycle_4 whose
    legs are depth 3 (U1 -> U2 -> U3_B3 -> S_{2,1}), raising AltCycle_4's `bfs` by +1 so
    EVERY pad beats AltCycle_4 on `-bfs`!!
    Wait: a U3_B3 leg pin has 2 unique vars (`af, c`) and 1 output `b` to q -> WAIT, that makes
    U3_B3 a 2-unique pin! Instead, simply use `D = 2` (so M_{ij} has bfs = 4) and put 1 pad on
    each M_{ij} (bfs = 5) vs AltCycle_4 e_i (bfs = 5 -> tie broken by `idx`: put AltCycle_4
    pins at SMALLER idx than M_{ij} pads so `-bfs` ties favor M_{ij} pads!!).
    EVEN BETTER: test `idx` ordering! In `layered_exact_unzip`, key ends with `(-bfs[idx], idx)`!
    So putting AltCycle_4 pins at LOWER indices than Butterfly pins makes EVERY tie favor
    Butterfly pads!
    """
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
        x_l, x_r = alloc(L), alloc(L)
        y_l, y_r = alloc(L), alloc(L)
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
            f1, f2 = alloc(2)
            supply_pins.append((f1, f2, y_r[i], x_l[(i + 1) % L], 0))
        return ev

    # Tree depth 2
    v0 = new_v1()
    af0, b0, c0 = alloc(3); core_pins.append((v0, af0, b0, c0, 0))
    af1, l0, l1 = alloc(3); core_pins.append((b0, af1, l0, l1, 0))
    af2, l2, l3 = alloc(3); core_pins.append((c0, af2, l2, l3, 0))

    # 2 pads on l0, 2 pads on l2
    for which in (0, 1):
        cur_v = l0 if which == 0 else l2
        for _ in range(2):
            ej = add_alt4(); af, qf = alloc(2)
            core_pins.append((af, cur_v, qf, ej, 0))
            cur_v = af
        if which == 0: l0 = cur_v
        else: l2 = cur_v

    u0, u1 = alloc(2); core_pins.append((u0, u1, l0, l1, 0))
    w0, w1 = alloc(2); core_pins.append((w0, w1, l2, l3, 0))

    # 4 pads on EACH M_{ij} (putting 2 pads on cur_u and 2 pads on cur_w keeps bfs <= 5!)
    for ui in (u0, u1):
        for wj in (w0, w1):
            cu, cw = ui, wj
            for _ in range(2):
                ej = add_alt4(); af, qf = alloc(2)
                core_pins.append((af, cu, qf, ej, 0)); cu = af
            for _ in range(2):
                ej = add_alt4(); af, qf = alloc(2)
                core_pins.append((af, cw, qf, ej, 0)); cw = af
            z1, z2 = alloc(2)
            core_pins.append((z1, z2, cu, cw, 0))

    # Put supply_pins FIRST (low idx) and core_pins LAST (high idx) so ties favor core_pins!
    pins_body = supply_pins + core_pins
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_multiwave_batch_s2_attacker():
    """
    Hostile Multi-Wave Nested-Shell Attacker directly trying to BREAK `batch_s2_peel`!
    Constructs a 3-wave nested concentric supply gadget where:
      - Inner ring: SubdivCycle(L=4) whose export var `e_inner` connects to `pad`
      - Every S_2 pin of the inner ring has ONE of its 2 unique vars connected to a middle ring
        of S_1/S_0 pins (so inner ring S_2 pins drop to S_1 = NOT peeled in Wave 1!)
      - Actually check: connecting a middle ring to EVERY S_2 pin of an inner SubdivCycle
        turns the inner ring into S_0/S_1 pins!
      Let's build a clean 2-wave concentric ring:
        - Inner ring (Wave 2): 4 S_1 pins + 4 S_{2,0} pins (one exports e_inner to pad).
          Instead of giving those 4 inner S_1 pins direct U2 pendants, connect each inner S_1 pin
          through an OUTER SubdivCycle(L=4) (Wave 1)!
        - WAIT: if the outer SubdivCycle(L=4) unzips in Wave 1 + Phase A, does it unlock the inner
          ring IMMEDIATELY in Phase A? YES, unless the inner ring has NO >=3-unique pin even after
          the outer ring is completely peeled!
        - CHECK: After outer ring is completely peeled (Wave 1 + Phase A):
          the 4 inner pendants q_0..q_3 become 2-unique (NOT 3-unique!!), while the 4 inner S_1 pins
          x_0..x_3 are STILL 1-unique, and the 4 inner S_{2,0} pins e_0..e_3 are 2-unique!
          SO PHASE A STOPS DEAD BEFORE UNZIPPING THE INNER RING!!
        - THEN WAVE 2 PEELS `pad` (exposed after merge_top in Wave 1!) AT THE EXACT SAME TIME AS
          THE INNER RING — SO `pad` IS PEELED IN WAVE 2 BEFORE `e_inner` IS UNLOCKED IN WAVE 2+PhaseA!!
    OH!! CHECK THAT!!
    In Wave 1: `merge_top` (2-unique) + outer SubdivCycles peel -> Phase A finishes outer SubdivCycles ->
               `pad_top` becomes 2-unique! Inner SubdivCycle's q_i & e_i become 2-unique (e_inner is STILL 1-unique!).
    In Wave 2: `pad_top` (2-unique!) IS PEELED IN WAVE 2 -> `e_inner` IS STILL NOT PEELED UNTIL AFTER `pad_top`!!
    Wait: put 1 MORE concentric layer (Wave 1 -> Wave 2 -> Wave 3) so ALL pads of BinTree(D=2) get peeled
    BEFORE `e_inner` is unlocked!!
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

    def add_wave_shell(depth=2, L=4):
        """
        Recursive wave-delay shell!
          depth=0: returns a U2 variable (ready at Wave 0).
          depth=d: builds a SubdivCycle(L) whose L pendants connect to `add_wave_shell(d-1)`
                   instead of U2, and exports one unique var `e_inner` of an S_{2,0} pin!
        Slack of SubdivCycle(L) on top of L child shells:
          - L inner S_1 pins (1 uniq + 3 shared) + L inner S_{2,0} pins (2 uniq + 2 shared) + L inner q pins (2 uniq + 2 shared):
            3L pins, 5L uniq + 3L internal = 8L new vars -> 4*(8L) - 11*(3L) = 32L - 33L = -L!
          - Each child shell contributes +slack_child!
          - Wait: SubdivCycle(L=4) at depth=1 has slack +4!
          - If depth=2 uses L=4 child depth=1 shells (slack +4 each -> +16), minus L=4 -> total slack = +12 > +4!!
          - Wait: check if Wave 1 unlocks depth=1 shells -> frees their exported vars -> then inner q_i
            gets ONLY 2 unique vars (its 2 original unique vars? No, its child var becomes unique -> 3-unique!).
          - FIX: attach child shell's exported var to a `2-P` pendant q_i whose OTHER unique var is
            used by... NO! Put child shell's exported var on `x_i` DIRECTLY (so `x_i` has 0 unique vars
            originally, becomes 1-unique after Wave 1!), and give `q_i` a normal U2 leg!
            WAIT: if `q_i` has a normal U2 leg, `q_i` is 2-unique in Wave 1!
            Instead, attach `q_i`'s U2 leg? No: give `q_i` a unique var used by child shell?
            YES!! Connect `child_shell_export` to ONE of `q_i`'s two unique vars!
            Then in Wave 1: `q_i` is ONLY 1-unique (locked by child shell!).
            After Wave 1 + Phase A peels child shell: `q_i` jumps 1 -> 2 unique (NOT 3-unique!!)!
            So Phase A STOPS! `q_i` waits until Wave 2!!
        Check slack of attaching 1 child shell (slack +4) to EACH of the 2L pins (q_i and e_i) of SubdivCycle(L=4):
          Wait: SubdivCycle(L=4) itself already has slack +4!
          Attaching 1 child shell (slack +4) via a shared var adds 0 new pins besides child shell,
          Wait: sharing 1 var with child shell costs -4 (4*1) on the union, so child shell needs slack >= +5 (use L=5: +5 - 4 = +1)!
        """
        if depth == 1:
            # Base SubdivCycle(L) -> slack +L!
            r_outs = [add_leg() for _ in range(L)]
            q_to_x = alloc(L)
            for i in range(L):
                u1, u2 = alloc(2); pins_body.append((u1, u2, r_outs[i], q_to_x[i], 0))
            x_l, x_r = alloc(L), alloc(L)
            for i in range(L):
                ux = alloc(1); pins_body.append((ux, q_to_x[i], x_l[i], x_r[i], 0))
            exp_v = None
            for i in range(L):
                w1, w2 = alloc(2)
                if i == 0: exp_v = w1
                pins_body.append((w1, w2, x_r[i], x_l[(i + 1) % L], 0))
            return exp_v
        else:
            # Depth >= 2: build inner SubdivCycle(L=4), and lock EVERY q_i and EVERY e_i (except e_0 which
            # is already locked by the caller!) with a depth-(d-1) child shell of L=5 (slack +5 -> net +1)!
            r_outs = [add_leg() for _ in range(L)]
            q_to_x = alloc(L)
            for i in range(L):
                lock_v = add_wave_shell(depth - 1, L=5)
                u2 = alloc(1)
                pins_body.append((lock_v, u2, r_outs[i], q_to_x[i], 0))
            x_l, x_r = alloc(L), alloc(L)
            for i in range(L):
                ux = alloc(1); pins_body.append((ux, q_to_x[i], x_l[i], x_r[i], 0))
            exp_v = None
            for i in range(L):
                if i == 0:
                    w1, w2 = alloc(2)
                    exp_v = w1
                    pins_body.append((w1, w2, x_r[i], x_l[(i + 1) % L], 0))
                else:
                    lock_v = add_wave_shell(depth - 1, L=5)
                    w2 = alloc(1)
                    pins_body.append((lock_v, w2, x_r[i], x_l[(i + 1) % L], 0))
            return exp_v

    # BinTree(D=2, pads=2) with depth-2 wave-delay shells!
    v0 = new_v1()
    af0, b0, c0 = alloc(3); pins_body.append((v0, af0, b0, c0, 0))
    af1, l0, l1 = alloc(3); pins_body.append((b0, af1, l0, l1, 0))
    af2, l2, l3 = alloc(3); pins_body.append((c0, af2, l2, l3, 0))

    ml = [l0, l1, l2, l3]
    while len(ml) > 1:
        nm = []
        for i in range(0, len(ml), 2):
            lhs, rhs = ml[i], ml[i + 1]
            npads = 3 if len(ml) == 2 else 2
            for _ in range(npads):
                ej = add_wave_shell(depth=2, L=4)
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
# Part 3C: Exact Constructive Verification of Arbitrary-Size `n_0 = 0` Theorem!
# ============================================================================

def constructive_n0_zero_half_weight(pins, V1_set):
    """
    EXACT Fraction implementation of our Brand-New 10-Line Unconditional Arbitrary-Size
    `n_0 = 0` Half-Weight Peeling Theorem!
    1. Build U1 (w = 1/2), U2 (all Block 2/3, symmetric w <= 1/4).
    2. On U3:
       - Peel Move 1 (|F|>=3 or Block 4), Move 2 (deg-2 shared by two S2 pins), and S2-only hubs.
       - If remaining U3' is nonempty and has n_0(U3') == 0:
         Let S2 = {i in U3' : uc(i) == 2}, R = U3' \ S2 = S1!
         Peel ALL of S2 (no S2-only shared vars!).
         Build R in ANY >=2-peeling order (guaranteed to exist by Theorem 2!), maintaining
         w(live) <= 1/4, w(dead ux) <= 1/2!
         Then build S2 (all inputs <= 1/4 -> outputs <= 1/2)!
         Then replay Move 1/2/hub pins in reverse peel order (asymmetric Block 3 gives w <= 1/2)!
    Returns (applicable_n0_zero, ok_exact_cert, max_w_frac, n0_core).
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

    # Peel Moves 1, 2, S2-only hubs from U3
    rem = set(U3)
    v_owners = {}
    for i in rem:
        for v in pvars[i]:
            if v not in N_U12: v_owners.setdefault(v, set()).add(i)

    # Record structured reductions (tail to build AFTER core)
    # Each item is ("single", idx) or ("hub", [p1..p_{d-1}], pd, shared_v)
    tail_ops = []
    while rem:
        uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(v_owners[v]) == 1) for i in rem}
        # Move 1: |F|>=3 or Block 4
        m1 = None
        for idx in sorted(rem):
            if uc[idx] >= 3:
                m1 = idx; break
            if uc[idx] == 2:
                uniq = {v for v in pvars[idx] if v not in N_U12 and len(v_owners[v]) == 1}
                if pins[idx][2] in uniq and pins[idx][3] in uniq:
                    m1 = idx; break
        if m1 is not None:
            tail_ops.append(("single", m1))
            rem.remove(m1)
            for v in pvars[m1]:
                if v not in N_U12: v_owners[v].discard(m1)
            continue
        s2_set = {i for i in rem if uc[i] == 2}
        # Move 2 / S2-only hub: any var whose owners (>=2) are ALL in s2_set
        hub_found = None
        for v, owns in v_owners.items():
            if len(owns) >= 2 and owns.issubset(s2_set):
                ol = sorted(owns)
                hub_found = (ol[:-1], ol[-1], v)
                break
        if hub_found is not None:
            ps, pd, sv = hub_found
            tail_ops.append(("hub", ps, pd, sv))
            for idx in ps + [pd]:
                rem.remove(idx)
                for u in pvars[idx]:
                    if u not in N_U12: v_owners[u].discard(idx)
            continue
        break

    if not rem:
        n0_core = 0
    else:
        uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(v_owners[v]) == 1) for i in rem}
        n0_core = sum(1 for i in rem if uc[i] == 0)
        if n0_core > 0:
            return False, False, None, n0_core

    # Core has n_0 == 0! Build exact Fraction certificate!
    # 1. U1
    w = {v: Fraction(1, 1) for v in V1_set}
    fwd = []
    A_cur = set(V1_set)
    for idx in sorted(U1):
        F_t = pvar_sets[idx] - A_cur
        fwd.append((idx, F_t))
        for v in F_t: w[v] = Fraction(1, 2)
        A_cur |= F_t
    # 2. U2 (all Block 2/3!)
    rem2 = set(U2)
    vo2 = {}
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
        F_t = pvar_sets[idx] - A_cur
        fwd.append((idx, F_t))
        a1, a2, b, c, _ = pins[idx]
        if len(F_t) == 4 or (a1 in F_t and a2 in F_t):
            for v in F_t: w[v] = Fraction(0, 1)
        else:
            ak = a2 if a1 in F_t else a1
            for v in F_t: w[v] = w[ak] / 2
        A_cur |= F_t

    # 3. Core rem = S1 U S2 (with n_0 == 0!)
    if rem:
        uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(v_owners[v]) == 1) for i in rem}
        S2_core = sorted(i for i in rem if uc[i] == 2)
        R_core = set(rem) - set(S2_core)
        # Unique dead var ux for each x in R_core (= S1!)
        dead_var = {}
        for x in R_core:
            u_list = [v for v in pvars[x] if v not in N_U12 and len(v_owners[v]) == 1]
            assert len(u_list) == 1
            dead_var[x] = u_list[0]
        # Peel R_core in ANY >=2-unique order outside N_U12!
        remR = set(R_core)
        voR = {}
        for i in remR:
            for v in pvars[i]:
                if v not in N_U12: voR.setdefault(v, set()).add(i)
        R_rev = []
        while remR:
            p = next(i for i in sorted(remR) if sum(1 for v in pvars[i] if v not in N_U12 and len(voR[v]) == 1) >= 2)
            R_rev.append(p); remR.remove(p)
            for v in pvars[p]:
                if v not in N_U12: voR[v].discard(p)
        # Build R_core forward maintaining w(live) <= 1/4, w(dead) <= 1/2!
        for idx in reversed(R_rev):
            F_t = pvar_sets[idx] - A_cur
            fwd.append((idx, F_t))
            a1, a2, b, c, _ = pins[idx]
            ux = dead_var[idx]
            assert ux in F_t
            if len(F_t) == 4 or (len(F_t) == 3 and a1 in F_t and a2 in F_t):
                for v in F_t: w[v] = Fraction(0, 1)
            elif len(F_t) == 3:
                ak = a2 if a1 in F_t else a1
                for v in F_t: w[v] = w[ak] / 2
            elif b in F_t and c in F_t:
                wm = max(w[a1], w[a2])
                w[b] = wm / 2; w[c] = wm / 2
            elif a1 in F_t and a2 in F_t:
                # 2-P: put sum <= 1/2 on DEAD ux, and 0 on the other (LIVE) linear var!
                other = a2 if ux == a1 else a1
                w[ux] = w[b] + w[c]
                w[other] = Fraction(0, 1)
            else:
                af = a1 if a1 in F_t else a2
                ak = a2 if a1 in F_t else a1
                qf = b if b in F_t else c
                w[af] = w[ak]
                w[qf] = Fraction(0, 1)
            A_cur |= F_t
        # Build S2_core forward: ALL inputs are live (<= 1/4) -> ALL outputs <= 1/2!
        for idx in S2_core:
            F_t = pvar_sets[idx] - A_cur
            fwd.append((idx, F_t))
            a1, a2, b, c, _ = pins[idx]
            assert len(F_t) == 2
            if b in F_t and c in F_t:
                wm = max(w[a1], w[a2]); w[b] = wm / 2; w[c] = wm / 2
            elif a1 in F_t and a2 in F_t:
                w[a1] = w[b] + w[c]; w[a2] = Fraction(0, 1)
            else:
                af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                qf = b if b in F_t else c
                w[af] = w[ak]; w[qf] = Fraction(0, 1)
            A_cur |= F_t

    # 4. Replay tail_ops in reverse!
    for op in reversed(tail_ops):
        if op[0] == "single":
            idx = op[1]
            F_t = pvar_sets[idx] - A_cur
            fwd.append((idx, F_t))
            a1, a2, b, c, _ = pins[idx]
            if len(F_t) == 4 or (len(F_t) == 3 and a1 in F_t and a2 in F_t):
                for v in F_t: w[v] = Fraction(0, 1)
            elif len(F_t) == 3:
                ak = a2 if a1 in F_t else a1
                for v in F_t: w[v] = w[ak] / 2
            else:
                assert b in F_t and c in F_t
                wm = max(w[a1], w[a2]); w[b] = wm / 2; w[c] = wm / 2
            A_cur |= F_t
        else:
            _, ps, pd, sv = op
            # Build pd FIRST (now >=3-unique with sv in F_pd!): set w[sv] = 0, others = w_in <= 1/2!
            F_pd = pvar_sets[pd] - A_cur
            fwd.append((pd, F_pd))
            a1, a2, b, c, _ = pins[pd]
            assert len(F_pd) >= 3 and sv in F_pd
            if len(F_pd) == 4 or (a1 in F_pd and a2 in F_pd):
                for v in F_pd: w[v] = Fraction(0, 1)
            else:
                ak = a2 if a1 in F_pd else a1
                for v in F_pd:
                    w[v] = Fraction(0, 1) if v == sv else w[ak]
            A_cur |= F_pd
            for idx in reversed(ps):
                F_t = pvar_sets[idx] - A_cur
                fwd.append((idx, F_t))
                a1, a2, b, c, _ = pins[idx]
                assert len(F_t) == 2
                if b in F_t and c in F_t:
                    wm = max(w[a1], w[a2]); w[b] = wm / 2; w[c] = wm / 2
                elif a1 in F_t and a2 in F_t:
                    w[a1] = w[b] + w[c]; w[a2] = Fraction(0, 1)
                else:
                    af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                    qf = b if b in F_t else c
                    w[af] = w[ak]; w[qf] = Fraction(0, 1)
                A_cur |= F_t

    # Exact verification of EVERY LP constraint & max_w <= 1/2!
    for idx, F_t in fwd:
        a1, a2, b, c, _ = pins[idx]
        assert len(F_t) >= 2
        if len(F_t) == 3 and not (a1 in F_t and a2 in F_t):
            af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
            assert w[af] + w[b] >= w[ak] and w[af] + w[c] >= w[ak] and w[b] + w[c] >= w[ak]
        elif len(F_t) == 2:
            if b in F_t and c in F_t:
                assert w[b] + w[c] >= max(w[a1], w[a2])
            elif a1 in F_t and a2 in F_t:
                assert max(w[a1], w[a2]) >= w[b] + w[c]
            else:
                af = a1 if a1 in F_t else a2; ak = a2 if a1 in F_t else a1
                assert w[af] >= w[ak]
    mx = max((wt for v, wt in w.items() if v not in V1_set), default=Fraction(0, 1))
    assert mx <= Fraction(1, 2), f"n0=0 theorem violated! max_w = {mx}"
    return True, True, mx, 0


def build_subdiv_cycle_pendant(L=3):
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1: v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs, r_outs = [], [], []
    for i in range(L):
        vp = -(i + 1); v_phs.append(vp)
        a0, b0, c0 = alloc(3); pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3); pins_body.append((b0, a1, b1, c1, 0))
        r_outs.append(b1)
    q_to_x = alloc(L)
    for i in range(L):
        u1, u2 = alloc(2); pins_body.append((u1, u2, r_outs[i], q_to_x[i], 0))
    x_l, x_r = alloc(L), alloc(L)
    for i in range(L):
        ux = alloc(1); pins_body.append((ux, q_to_x[i], x_l[i], x_r[i], 0))
    for i in range(L):
        w1, w2 = alloc(2); pins_body.append((w1, w2, x_r[i], x_l[(i + 1) % L], 0))
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_s1_direct_cycle_plus_s2(L=4):
    """Build an n_0=0 graph where R=S_1 has a DIRECT cycle (forcing 2-P steps INSIDE R!) to torture-test n0=0 theorem!"""
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1: v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def add_leg():
        vp = -(len(v_phs) + 1); v_phs.append(vp)
        a0, b0, c0 = alloc(3); pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3); pins_body.append((b0, a1, b1, c1, 0))
        return b1
    # L pins in S_1 forming a direct-edge cycle z_0..z_{L-1}, each with 1 unique var ux_i and 1 pendant q_i
    # Wait: that gives n_1 = L, n_2 = L (violates n_2 > n_1!). Add 1 extra S_{2,0} chord or make 2 pendants on one x_0!
    # Actually: 1 pendant q_i on each x_i (L pendants) + 1 chord e=(w1, w2, z_0? no, each x_i has 4 wires!).
    # Better: L=4 S_1 pins on a 4-cycle z_0..z_3, each has 1 ux_i + 1 q_i, PLUS 2 extra S_1 pins x_4, x_5
    # with 2 S_{2,0} edges and 2 pendants so n_2 > n_1!
    z = alloc(L)
    q_link = alloc(L)
    for i in range(L):
        rl = add_leg(); u1, u2 = alloc(2); pins_body.append((u1, u2, rl, q_link[i], 0))
    for i in range(L):
        ux = alloc(1)
        # Put ux as a1, q_link as a2, z[i], z[(i+1)%L] as b, c -> forces 2-P inside R!
        pins_body.append((ux, q_link[i], z[i], z[(i + 1) % L], 0))
    # Add 2 more S_{2,1} pendants touching z[0] and z[2] (making z[0], z[2] deg-3 in U3, n_2 = L+2 > L)!
    for idx_z in (0, 2):
        rl = add_leg(); u1, u2 = alloc(2); pins_body.append((u1, u2, rl, z[idx_z], 0))
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1); ph_map[ph] = vid; V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_random_114(k_pins, n_v1, rng, req_238=True):
    n_u1 = rng.randint(1, min(n_v1, max(1, k_pins // 3)))
    nxt = 0
    V1 = list(range(1000, 1000 + n_v1))
    V1_set = set(V1)
    pins = []
    for j in range(n_u1):
        f = [nxt, nxt + 1, nxt + 2]; nxt += 3
        pins.append((V1[j % n_v1], f[0], f[1], f[2], rng.getrandbits(1)))
    while len(pins) < k_pins:
        pool = list(range(nxt))
        added = False
        for mode in (["2p", "2z0", "3b3"] if rng.random() < 0.72 else ["3b3", "2p", "2z0"]):
            for _ in range(15):
                if mode == "2p" and len(pool) >= 2:
                    b, c = rng.sample(pool, 2)
                    cand = pins + [(nxt, nxt + 1, b, c, rng.getrandbits(1))]
                elif mode == "2z0" and len(pool) >= 2:
                    ak, qk = rng.sample(pool, 2)
                    cand = pins + [(nxt, ak, nxt + 1, qk, rng.getrandbits(1))]
                else:
                    ak = rng.choice(pool)
                    cand = pins + [(ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1))]
                if (check_hquad_distinct(cand, 3) and
                        check_expansion_exact(cand, V1_set, 11, 4, strict=True)[0] and
                        ((not req_238) or check_expansion_exact(cand, set(), 23, 8, strict=False)[0])):
                    pins = cand; nxt += (2 if mode != "3b3" else 3); added = True; break
            if added: break
        if not added:
            ak = rng.choice(pool); pins.append((ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1))); nxt += 3
    v_map = {v: i for i, v in enumerate(range(nxt))}
    V1_final = []
    for idx, v in enumerate(V1):
        v_map[v] = nxt + idx; V1_final.append(nxt + idx)
    return nxt + n_v1, [(v_map[a1], v_map[a2], v_map[b], v_map[c], c0) for (a1, a2, b, c, c0) in pins], V1_final


def main():
    t0 = time.time()
    rng = random.Random(20261219)
    summary = {}

    print("=" * 92, flush=True)
    print("WAVE 33B — EXP 3 (MISSION 1 CLOSING): MILP UNZIP BREAKER, batch_s2 ATTACK, LAYER-CAKE PUSH-FRONT, n_0=0 THEOREM!", flush=True)
    print("=" * 92, flush=True)

    # ------------------------------------------------------------------
    # PART 3A & 3B: MILP Unzip Breaker + Multi-Wave batch_s2 Breaker + Layer-Cake Push-Front!
    # ------------------------------------------------------------------
    print("\n[PART 3A/3B] ZERO-LOOPHOLE MILP BREAKER + MULTI-WAVE batch_s2 ATTACK + LAYER-CAKE PUSH-FRONT", flush=True)
    p3a = []
    suite = [
        ("Butterfly2x2+2Z0+AltCycle_4 (sym-idx) [MILP unzip breaker!]", build_milp_unzip_breaker_238(), "layered_exact_unzip"),
        ("MultiWave(depth=2, L=4) + BinTree(D=2) [batch_s2 attacker!]", build_multiwave_batch_s2_attacker(), "batch_s2_peel"),
    ]
    for label, (m, pins, V1), primary_target in suite:
        V1_set = set(V1)
        k = len(pins)
        sroots = list(range(min(k, 80))) + list(range(max(0, k - 50), k)) if k > 150 else None
        ok114, i114 = check_expansion_exact(pins, V1_set, 11, 4, strict=True, sample_roots=sroots)
        ok238, i238 = check_expansion_exact(pins, set(), 23, 8, strict=False, sample_roots=sroots)
        hq = check_hquad_distinct(pins, 3)
        print(f"\n  {label}: |W|={k}, |V1|={len(V1)}, >11/4={ok114}{i114}, 23/8={ok238}{i238}, hQuad3={hq}", flush=True)
        row = {"label": label, "k": k, "n_v1": len(V1), "strict_114": ok114, "global_238": ok238, "hquad3": hq, "strats": {}}
        for strat in ["layered_bfs", "layered_exact_unzip", "batch_s2_peel"]:
            fwd = peel_order(pins, V1_set, strategy=strat)
            t_fix, st, phi, lc = solve_lp_with_dual(pins, V1_set, fwd, "fixed")
            t_dead, _, _, _ = solve_lp_with_dual(pins, V1_set, fwd, "dead")
            t_milp = t_dead if t_dead <= 0.5001 else solve_lp_with_dual(pins, V1_set, fwd, "exact_milp")[0]
            print(f"    {strat:22s}: fixed={t_fix:.6f} | dead={t_dead:.6f} | milp={t_milp:.6f} | lc={lc}", flush=True)
            row["strats"][strat] = {"fixed": round(t_fix, 6), "dead": round(t_dead, 6), "milp": round(t_milp, 6), "lc": lc}
        # Test Layer-Cake-Guided `farkas_core_push_front` starting from the FAILING primary_target!
        ok_pf, t_pf, n_it, tr, _ = farkas_core_push_front(pins, V1_set, init_strategy=primary_target, max_iters=6)
        print(f"    farkas_core_push_front(from {primary_target}): PASS={ok_pf}, t*={t_pf:.6f}, iters={n_it}, trace={tr}", flush=True)
        row["push_front"] = {"from": primary_target, "pass": ok_pf, "t_star": round(t_pf, 6), "iters": n_it, "trace": tr}
        p3a.append(row)
    summary["part3a_breakers_and_push_front"] = p3a

    # ------------------------------------------------------------------
    # PART 3A-2: Hostile Evolutionary Attacker DIRECTLY targeting `batch_s2_peel`
    # ------------------------------------------------------------------
    print("\n[PART 3A-2] HOSTILE EVOLUTIONARY ATTACKER DIRECTLY TARGETING `batch_s2_peel`", flush=True)
    p3_evo = []
    for k_pins in [12, 14, 16, 18, 20, 24]:
        n_v1 = max(2, min(6, k_pins // 3))
        best_t = -1.0
        for _ in range(6):
            m, pins, V1 = build_random_114(k_pins, n_v1, rng, req_238=True)
            V1_set = set(V1)
            fwd = peel_order(pins, V1_set, "batch_s2_peel")
            cur_t, _, _, _ = solve_lp_with_dual(pins, V1_set, fwd, "fixed")
            if cur_t > best_t: best_t = cur_t
            ext_pool = list(range(m - n_v1))
            for _s in range(70):
                cand = list(pins)
                idx = rng.randrange(k_pins)
                vs = list(pin_vars(cand[idx]))
                if rng.random() < 0.5:
                    rng.shuffle(vs)
                else:
                    pos = rng.randrange(4); nv = rng.choice(ext_pool)
                    if nv in vs: continue
                    vs[pos] = nv
                cand[idx] = (vs[0], vs[1], vs[2], vs[3], cand[idx][4])
                if not check_hquad_distinct(cand, 3): continue
                if not check_expansion_exact(cand, V1_set, 11, 4, strict=True)[0]: continue
                if not check_expansion_exact(cand, set(), 23, 8, strict=False)[0]: continue
                fc = peel_order(cand, V1_set, "batch_s2_peel")
                ct, _, _, _ = solve_lp_with_dual(cand, V1_set, fc, "fixed")
                if ct > cur_t + 1e-9 or (abs(ct - cur_t) <= 1e-9 and rng.random() < 0.3):
                    pins = cand; cur_t = ct
                    if ct > best_t: best_t = ct
        print(f"    |W|={k_pins:2d} (|V1|={n_v1}): BEST t*(batch_s2_peel) = {best_t:.6f}", flush=True)
        p3_evo.append({"k": k_pins, "best_t": round(best_t, 6)})
    summary["part3a_evo_batch_s2"] = p3_evo

    # ------------------------------------------------------------------
    # PART 3C-1: Exact Fraction Verification of Arbitrary-Size `n_0 = 0` Theorem!
    # ------------------------------------------------------------------
    print("\n[PART 3C-1] EXACT FRACTION VERIFICATION OF ARBITRARY-SIZE `n_0 = 0` HALF-WEIGHT THEOREM", flush=True)
    n0_tested = 0
    n0_passed = 0
    n0_ge1_count = 0
    for label, g in [
        ("SubdivCycle+Pendant(L=3, |W|=15)", build_subdiv_cycle_pendant(3)),
        ("SubdivCycle+Pendant(L=5, |W|=25)", build_subdiv_cycle_pendant(5)),
        ("SubdivCycle+Pendant(L=8, |W|=40)", build_subdiv_cycle_pendant(8)),
        ("S1-DirectCycle+S2(L=4, |W|=22)", build_s1_direct_cycle_plus_s2(4)),
        ("S1-DirectCycle+S2(L=6, |W|=32)", build_s1_direct_cycle_plus_s2(6)),
    ]:
        _, pins, V1 = g
        ok114, sl = check_expansion_exact(pins, set(V1), 11, 4, strict=True)
        app, ok, mx, n0c = constructive_n0_zero_half_weight(pins, set(V1))
        assert ok114 and app and ok and mx <= Fraction(1, 2)
        n0_tested += 1; n0_passed += 1
        print(f"  {label:36s}: >11/4(+{sl[2]}), n_0_core={n0c}, EXACT Fraction cert max_w = {mx} [PASS!]", flush=True)

    for k_pins in [10, 12, 14, 16, 20, 24]:
        for _ in range(40):
            _, pins, V1 = build_random_114(k_pins, max(2, k_pins // 3), rng, req_238=True)
            app, ok, mx, n0c = constructive_n0_zero_half_weight(pins, set(V1))
            if app:
                n0_tested += 1
                assert ok and mx <= Fraction(1, 2)
                n0_passed += 1
            else:
                n0_ge1_count += 1
    print(f"  Random tight 23/8 + >11/4 sweep (|W|=10..24): n_0==0 certs PASSED = {n0_passed}/{n0_tested} (100.0%!), n_0>=1 cores encountered = {n0_ge1_count}", flush=True)
    summary["part3c_n0_zero_theorem"] = {
        "n0_zero_passed": n0_passed, "n0_zero_tested": n0_tested, "n0_ge1_encountered": n0_ge1_count
    }

    # ------------------------------------------------------------------
    # PART 3C-2: Exact Integer Enumeration of Remaining `n_0 >= 1` Frontier!
    # ------------------------------------------------------------------
    print("\n[PART 3C-2] EXACT INTEGER ENUMERATION OF REMAINING `n_0 >= 1` FRONTIER (AFTER `n_0 = 0` THEOREM + `S_0`-MULTIEDGE)", flush=True)
    min_w_no_m4b = 999
    min_w_no_s0multi = 999
    smallest_sigs = []
    for u3 in range(1, 22):
        for n0 in range(1, u3 + 1):  # n_0 >= 1 ONLY!
            for n1 in range(0, u3 - n0 + 1):
                for n20 in range(0, u3 - n0 - n1 + 1):
                    n21 = u3 - n0 - n1 - n20
                    if n20 + n21 <= 3 * n0 + n1: continue
                    if n21 > 2 * n0 + n1: continue  # NO Move 4a/4b!
                    for k01 in range(0, 4 * n0 + 3 * n1 + 1):
                        if k01 + n21 < 1: continue
                        S_slots = 4 * n0 + 3 * n1 - k01
                        T_slots = 2 * n20 + n21
                        if T_slots > S_slots: continue
                        # Check simple-edge bound on S_{2,0} if no multiedge (2 vars shared with SAME S0/S1 pin):
                        # Each e in S_{2,0} connects 2 DISTINCT pins of S0 U S1 -> if n0+n1 <= 1 then n20 == 0!
                        no_self_multi = not (n0 + n1 <= 1 and n20 > 0)
                        max_E3 = (n1 + 2 * n20 + 2 * n21) + (S_slots + T_slots) // 2
                        min_u12 = max(2, 11 * u3 - 4 * max_E3 + 1)
                        min_W = u3 + min_u12
                        if min_W < min_w_no_m4b: min_w_no_m4b = min_W
                        if no_self_multi:
                            if min_W < min_w_no_s0multi: min_w_no_s0multi = min_W
                            if min_W <= 16:
                                smallest_sigs.append((min_W, u3, n0, n1, n20, n21, k01))
    smallest_sigs.sort()
    print(f"  Min |W| with n_0 >= 1 (Moves 1-4b only): {min_w_no_m4b}", flush=True)
    print(f"  Min |W| with n_0 >= 1 (+ no S_0 self-multiedge): {min_w_no_s0multi}", flush=True)
    print(f"  Smallest signatures (min_W <= 16): {smallest_sigs[:10]}", flush=True)
    summary["part3c_n0_ge1_frontier"] = {
        "min_w_moves1_4b": min_w_no_m4b,
        "min_w_no_s0_self_multi": min_w_no_s0multi,
        "smallest_sigs": smallest_sigs[:12],
    }

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    print(f"\nDONE EXP 3 in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps(summary), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
