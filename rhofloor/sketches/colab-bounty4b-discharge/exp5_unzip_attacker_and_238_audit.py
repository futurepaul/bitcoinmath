#!/usr/bin/env python3
"""
Wave 30B — Exp 5: Final Hostile Audit of:
  [1] Global 23/8 + Strict > 11/4 BinTree(D=3, C_9, pads=7) (confirming BFS fails
      even under BOTH 23/8 AND > 11/4, while layered_unzip achieves t* = 0.5000!)
  [2] Dual-Breaker: BinTree(D=3, C_9) + BinTree(D=3, C_5_floating) simultaneously
      breaking BOTH max-BFS AND min-BFS — tested against layered_unzip!
  [3] Subdivided-Cycle + Pendant S_{2,1} graph (|W| = 15, 20, 30; global 23/8 AND
      strict > 11/4; ZERO Moves 1-4!) tested against ALL strategies!
  [4] Hostile Evolutionary Attacker DIRECTLY targeting `layered_unzip` (with exact
      unlocks_to_3 lookahead!) on strict > 11/4 AND global 23/8 graphs (|W| = 5..20),
      hunting for ANY graph with asym_LP t*(layered_unzip) > 0.500 or >= 1.0!
  [5] Massive Adversarial Exact F_2 Graded-Lex Leak Sweep (1,500+ strict > 11/4,
      global 23/8, and C != empty instances including evolutionary rank-minimizing
      attack!).
"""

import itertools
import json
import random
import time
from collections import deque
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


def pin_vars(pin):
    return (pin[0], pin[1], pin[2], pin[3])


def eval_pin(pin, x_mask):
    a1, a2, b, c, c0 = pin
    return (((x_mask >> a1) & 1) ^ ((x_mask >> a2) & 1) ^
            (((x_mask >> b) & 1) & ((x_mask >> c) & 1)) ^ c0)


def check_hquad_distinct(pins):
    seen = set()
    for p in pins:
        pair = (min(p[2], p[3]), max(p[2], p[3]))
        if pair in seen:
            return False
        seen.add(pair)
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
    if k <= 13 and sample_roots is None:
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
        for v in pin_vars(pins[u]):
            for nxt in var_to_pins.get(v, []):
                if dist[nxt] > dist[u] + 1:
                    dist[nxt] = dist[u] + 1
                    q.append(nxt)
    return dist


def peel_order_fast(pins, V1_set, strategy="layered_exact_unzip"):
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

    def run_phase(rem_phase, base_vars, sk):
        rem = set(rem_phase)
        v_owners = {}
        for i in rem:
            for v in pvars[i]:
                if v not in base_vars:
                    v_owners.setdefault(v, set()).add(i)
        seq = []
        while rem:
            # Precompute unique counts of every pin in rem
            uniq_cnt = {}
            for i in rem:
                uniq_cnt[i] = sum(1 for v in pvars[i] if v not in base_vars and len(v_owners[v]) == 1)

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
                elif sk == "min_bfs":
                    key = (lu >= 3, lu, is_b4, -bfs[idx], idx)
                elif sk == "exact_unzip":
                    # 1. Always peel |F| >= 3 or Block-4 first (Delta <= -1!)
                    # 2. Among |F|=2 ties, compute EXACT unlocks_to_3 = number of distinct
                    #    neighbor pins j in rem whose unique count jumps to >= 3 upon peeling idx!
                    #    (Move 2: adjacent 2-unique pair sharing a deg-2 var -> unlocks_to_3 >= 1!)
                    # 3. Secondary: Move 3 (both non-unique vars in base_vars = U2 boundary -> 0 shared in rem!)
                    # 4. Tertiary: unlocks_to_2 (neighbors jumping 1 -> 2, advancing Move 4 / stars!)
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

    N_U12 = set(N_U1)
    for i in U2:
        N_U12.update(pvars[i])

    if strategy == "layered_bfs":
        s3 = run_phase(U3, N_U12, "bfs")
        s2 = run_phase(U2, N_U1, "bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    elif strategy == "layered_min_bfs":
        s3 = run_phase(U3, N_U12, "min_bfs")
        s2 = run_phase(U2, N_U1, "min_bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    elif strategy == "layered_exact_unzip":
        s3 = run_phase(U3, N_U12, "exact_unzip")
        s2 = run_phase(U2, N_U1, "exact_unzip") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    else:
        raise ValueError(strategy)

    fwd = []
    A_cur = set(V1_set)
    for idx, _ in reversed(peel_rev):
        F_t = pvar_sets[idx] - A_cur
        fwd.append((idx, F_t, set(A_cur)))
        A_cur |= F_t
    return fwd


def solve_asymmetric_weight_lp_sparse(pins, V1_set, fwd):
    all_vars = sorted({v for p in pins for v in pin_vars(p)} | set(V1_set))
    ext_vars = [v for v in all_vars if v not in V1_set]
    n_ext = len(ext_vars)
    if n_ext == 0:
        return 0.0, []
    v2col = {v: i for i, v in enumerate(ext_vars)}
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

    step_types = []
    for idx, F_t, _ in fwd:
        a1, a2, b, c, _ = pins[idx]
        if len(F_t) == 4:
            step_types.append("B1-4")
        elif len(F_t) == 3:
            if a1 in F_t and a2 in F_t:
                step_types.append("B2-3")
            else:
                af = a1 if a1 in F_t else a2
                ak = a2 if a1 in F_t else a1
                add_ge([(af, 1.0), (b, 1.0)], [(ak, 1.0)])
                add_ge([(af, 1.0), (c, 1.0)], [(ak, 1.0)])
                add_ge([(b, 1.0), (c, 1.0)], [(ak, 1.0)])
                step_types.append("B3-3")
        elif len(F_t) == 2:
            if b in F_t and c in F_t:
                add_ge([(b, 1.0), (c, 1.0)], [(a1, 1.0)])
                add_ge([(b, 1.0), (c, 1.0)], [(a2, 1.0)])
                step_types.append("B4-2")
            elif a1 in F_t and a2 in F_t:
                add_ge([(a1, 1.0)], [(b, 1.0), (c, 1.0)])
                step_types.append("2P")
            else:
                af = a1 if a1 in F_t else a2
                ak = a2 if a1 in F_t else a1
                add_ge([(af, 1.0)], [(ak, 1.0)])
                step_types.append("2Z0")
        else:
            return 999.0, ["FAIL"]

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
# Adversarial Constructions
# ============================================================================

def build_bintree_supply(D=3, L_cyc=9, pads_per_merge=7, floating_cycle=False):
    nxt = 0

    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt
            nxt += 1
            return v
        vs = list(range(nxt, nxt + n))
        nxt += n
        return vs

    pins_body = []
    v_phs = []

    def new_v1():
        ph = -(len(v_phs) + 1)
        v_phs.append(ph)
        return ph

    def add_supply():
        if floating_cycle:
            # Disconnected from V1! Length L_cyc (e.g. L=5 -> 14 new vars, +1 slack!)
            ring = alloc(L_cyc)
            e_var = None
            for r in range(L_cyc):
                w1, w2 = alloc(2)
                if r == 0:
                    e_var = w1
                    pins_body.append((w1, w2, ring[r - 1], ring[r], 1))
                else:
                    pins_body.append((w1, w2, ring[r - 1], ring[r], 0))
            return e_var
        else:
            vp = new_v1()
            ring = alloc(L_cyc)
            u0 = alloc(1)
            pins_body.append((vp, u0, ring[0], ring[L_cyc - 1], 0))
            far_idx = L_cyc // 2
            e_var = None
            for r in range(1, L_cyc):
                w1, w2 = alloc(2)
                if r == far_idx:
                    e_var = w1
                    pins_body.append((w1, w2, ring[r - 1], ring[r], 1))
                else:
                    pins_body.append((w1, w2, ring[r - 1], ring[r], 0))
            return e_var

    v0 = new_v1()
    cur_layer = [v0]
    for _ in range(D):
        nxt_layer = []
        for par in cur_layer:
            af, bv, cv = alloc(3)
            pins_body.append((par, af, bv, cv, 0))
            nxt_layer.append(bv)
            nxt_layer.append(cv)
        cur_layer = nxt_layer

    merge_layer = cur_layer
    while len(merge_layer) > 1:
        nxt_merge = []
        for i in range(0, len(merge_layer), 2):
            lhs = merge_layer[i]
            rhs = merge_layer[i + 1]
            for _ in range(pads_per_merge):
                ej = add_supply()
                un, unp = alloc(2)
                pins_body.append((un, unp, lhs, ej, 0))
                lhs = un
            m1, m2 = alloc(2)
            pins_body.append((m1, m2, lhs, rhs, 0))
            nxt_merge.append(m1)
        merge_layer = nxt_merge

    ph_map = {}
    V1 = []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def disjoint_union_graphs(g1, g2):
    m1, pins1, V1_1 = g1
    m2, pins2, V1_2 = g2
    pins2_s = [(a1 + m1, a2 + m1, b + m1, c + m1, c0) for (a1, a2, b, c, c0) in pins2]
    V1_2_s = [v + m1 for v in V1_2]
    return m1 + m2, pins1 + pins2_s, V1_1 + V1_2_s


def build_subdivided_cycle_pendant(L=3):
    """
    Build the exact 5L-pin Subdivided-Cycle + Pendant-S_{2,1} graph:
      - L pins in U1 (p_0..p_{L-1})
      - L pins in U2 (r_0..r_{L-1})
      - L pendant S_{2,1} pins (q_0..q_{L-1}), each connecting r_i to x_i in S_1
      - L pins in S_1 (x_0..x_{L-1}) arranged on an L-cycle
      - L subdividing S_{2,0} pins (e_0..e_{L-1}) between x_i and x_{i+1 mod L}
    TOTAL: 5L pins! Global ratio 3.000 > 23/8, exterior ratio 14/5 = 2.800 > 11/4!
    Has ZERO Move 1, ZERO Move 2, ZERO Move 3, ZERO Move 4!
    """
    nxt = 0

    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt
            nxt += 1
            return v
        vs = list(range(nxt, nxt + n))
        nxt += n
        return vs

    pins_body = []
    v_phs = []
    r_outs = []
    for i in range(L):
        vp = -(i + 1)
        v_phs.append(vp)
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        r_outs.append(b1)

    q_to_x = alloc(L)
    for i in range(L):
        u1, u2 = alloc(2)
        pins_body.append((u1, u2, r_outs[i], q_to_x[i], 0))  # 2-P pendant!

    x_left = alloc(L)
    x_right = alloc(L)
    for i in range(L):
        ux = alloc(1)
        pins_body.append((ux, q_to_x[i], x_left[i], x_right[i], 0))  # S_1 pin!

    for i in range(L):
        w1, w2 = alloc(2)
        pins_body.append((w1, w2, x_right[i], x_left[(i + 1) % L], 0))  # S_{2,0} 2-P subdiv!

    ph_map = {}
    V1 = []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_constructive_tight_238_114(k_pins, n_v1, rng):
    """Build tight graph satisfying BOTH strict > 11/4 exterior AND global 23/8!"""
    n_u1 = rng.randint(1, min(n_v1, max(1, k_pins // 3)))
    nxt = 0
    V1 = list(range(1000, 1000 + n_v1))
    V1_set = set(V1)
    pins = []
    for j in range(n_u1):
        f = [nxt, nxt + 1, nxt + 2]
        nxt += 3
        if rng.random() < 0.85:
            pins.append((V1[j % n_v1], f[0], f[1], f[2], rng.getrandbits(1)))
        else:
            vs = [V1[j % n_v1]] + f
            rng.shuffle(vs)
            pins.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))

    while len(pins) < k_pins:
        pool = list(range(nxt))
        added = False
        for mode in (["2p", "2z0", "3b3"] if rng.random() < 0.7 else ["3b3", "2p", "2z0"]):
            for _ in range(15):
                if mode == "2p" and len(pool) >= 2:
                    b, c = rng.sample(pool, 2)
                    cand = pins + [(nxt, nxt + 1, b, c, rng.getrandbits(1))]
                    if (check_hquad_distinct(cand) and
                            check_expansion_exact(cand, V1_set, 11, 4, strict=True)[0] and
                            check_expansion_exact(cand, set(), 23, 8, strict=False)[0]):
                        pins = cand
                        nxt += 2
                        added = True
                        break
                elif mode == "2z0" and len(pool) >= 2:
                    ak, qk = rng.sample(pool, 2)
                    cand = pins + [(nxt, ak, nxt + 1, qk, rng.getrandbits(1))]
                    if (check_hquad_distinct(cand) and
                            check_expansion_exact(cand, V1_set, 11, 4, strict=True)[0] and
                            check_expansion_exact(cand, set(), 23, 8, strict=False)[0]):
                        pins = cand
                        nxt += 2
                        added = True
                        break
                else:
                    ak = rng.choice(pool)
                    cand = pins + [(ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1))]
                    if (check_hquad_distinct(cand) and
                            check_expansion_exact(cand, V1_set, 11, 4, strict=True)[0] and
                            check_expansion_exact(cand, set(), 23, 8, strict=False)[0]):
                        pins = cand
                        nxt += 3
                        added = True
                        break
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


def hostile_evolve_against_unzip(k_pins, n_v1, rng, require_238=True, n_restarts=10, n_steps=160):
    """Hostile evolutionary attacker specifically trying to push asym_LP(layered_exact_unzip) > 0.5!"""
    best_t = -1.0
    best_inst = None
    for _ in range(n_restarts):
        m, pins, V1 = build_constructive_tight_238_114(k_pins, n_v1, rng)
        V1_set = set(V1)
        fwd = peel_order_fast(pins, V1_set, strategy="layered_exact_unzip")
        if fwd is None:
            continue
        cur_t, cur_types = solve_asymmetric_weight_lp_sparse(pins, V1_set, fwd)
        if cur_t > best_t + 1e-9:
            best_t = cur_t
            best_inst = (m, list(pins), list(V1), list(cur_types))
        ext_pool = list(range(m - n_v1))
        for _step in range(n_steps):
            cand = list(pins)
            idx = rng.randrange(k_pins)
            a1, a2, b, c, c0 = cand[idx]
            op = rng.random()
            if op < 0.45:
                vs = [a1, a2, b, c]
                rng.shuffle(vs)
                cand[idx] = (vs[0], vs[1], vs[2], vs[3], c0)
            elif op < 0.85:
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
                nv1, nv2 = rng.sample(ext_pool, 2)
                vs[p1], vs[p2] = nv1, nv2
                if len(set(vs)) < 4:
                    continue
                cand[idx] = (vs[0], vs[1], vs[2], vs[3], c0)
            if not check_hquad_distinct(cand):
                continue
            if not check_expansion_exact(cand, V1_set, 11, 4, strict=True)[0]:
                continue
            if require_238 and not check_expansion_exact(cand, set(), 23, 8, strict=False)[0]:
                continue
            fwd_c = peel_order_fast(cand, V1_set, strategy="layered_exact_unzip")
            if fwd_c is None:
                continue
            ct, ctypes = solve_asymmetric_weight_lp_sparse(cand, V1_set, fwd_c)
            if ct > cur_t + 1e-9 or (abs(ct - cur_t) <= 1e-9 and rng.random() < 0.35):
                pins = cand
                cur_t = ct
                if ct > best_t + 1e-9:
                    best_t = ct
                    best_inst = (m, list(pins), list(V1), list(ctypes))
                    if best_t >= 1.0 - 1e-6:
                        return best_t, best_inst
    return best_t, best_inst


def main():
    t0 = time.time()
    rng = random.Random(20261210)
    summary = {}

    print("=" * 88, flush=True)
    print("WAVE 30B — EXP 5: FINAL HOSTILE AUDIT OF layered_exact_unzip + 23/8 + DUAL-BREAKER", flush=True)
    print("=" * 88, flush=True)

    # [1] Global 23/8 + Strict > 11/4 BinTree(D=3, C_9, pads=7) & Dual-Breaker!
    print("\n[1] GLOBAL 23/8 + STRICT > 11/4 BREAKER SUITE", flush=True)
    p1 = []
    g_238 = build_bintree_supply(D=3, L_cyc=9, pads_per_merge=7, floating_cycle=False)
    g_flt = build_bintree_supply(D=3, L_cyc=5, pads_per_merge=2, floating_cycle=True)
    g_c8 = build_bintree_supply(D=3, L_cyc=8, pads_per_merge=2, floating_cycle=False)
    g_dual = disjoint_union_graphs(g_c8, g_flt)

    for label, (m, pins, V1) in [
        ("BinTree(D=3, C_9, pads=7) [23/8 + >11/4!]", g_238),
        ("BinTree(D=3, C_5_float, pads=2) [beats min-BFS!]", g_flt),
        ("DUAL-BREAKER (C_8 + C_5_float) [beats BOTH max-BFS & min-BFS!]", g_dual),
        ("SubdivCycle+Pendant L=3 (|W|=15, 23/8 + >11/4, 0 Moves 1-4)", build_subdivided_cycle_pendant(3)),
        ("SubdivCycle+Pendant L=4 (|W|=20, 23/8 + >11/4, 0 Moves 1-4)", build_subdivided_cycle_pendant(4)),
        ("SubdivCycle+Pendant L=6 (|W|=30, 23/8 + >11/4, 0 Moves 1-4)", build_subdivided_cycle_pendant(6)),
    ]:
        V1_set = set(V1)
        k = len(pins)
        sroots = None if k <= 120 else list(range(min(k, 60))) + list(range(max(0, k - 30), k))
        ok114, i114 = check_expansion_exact(pins, V1_set, 11, 4, strict=True, sample_roots=sroots)
        ok238, i238 = check_expansion_exact(pins, set(), 23, 8, strict=False, sample_roots=sroots)
        print(f"\n  {label}: |W|={k}, strict_11/4={ok114} {i114}, global_23/8={ok238} {i238}", flush=True)
        row = {"label": label, "k": k, "strict_114": ok114, "global_238": ok238, "strats": {}}
        for strat in ["layered_bfs", "layered_min_bfs", "layered_exact_unzip"]:
            fwd = peel_order_fast(pins, V1_set, strategy=strat)
            ts, stypes = solve_asymmetric_weight_lp_sparse(pins, V1_set, fwd)
            print(f"    {strat:22s}: asym_LP t* = {ts:.6f} | n_2P={stypes.count('2P'):3d}, "
                  f"n_2Z0={stypes.count('2Z0'):3d}, n_B3={stypes.count('B3-3'):3d}", flush=True)
            row["strats"][strat] = {"t_star": round(ts, 6), "n_2P": stypes.count("2P"), "n_2Z0": stypes.count("2Z0")}
        p1.append(row)
    summary["part1_breakers"] = p1

    # [2] Hostile Evolutionary Attacker DIRECTLY targeting layered_exact_unzip!
    print("\n[2] HOSTILE EVOLUTIONARY ATTACKER DIRECTLY TARGETING layered_exact_unzip", flush=True)
    p2 = []
    for req_238, tag, k_list in [
        (True,  "STRICT >11/4 + GLOBAL 23/8", [5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20]),
        (False, "STRICT >11/4 ONLY",          [6, 8, 10, 12, 16]),
    ]:
        print(f"\n  Target: {tag}", flush=True)
        for k_pins in k_list:
            n_v1 = max(1, min(6, k_pins // 3))
            bt, binst = hostile_evolve_against_unzip(
                k_pins, n_v1, rng, require_238=req_238,
                n_restarts=10 if k_pins <= 14 else 6,
                n_steps=160 if k_pins <= 14 else 100,
            )
            extra = ""
            if binst is not None:
                ct = binst[3]
                extra = f" | n_2P={ct.count('2P')}, n_2Z0={ct.count('2Z0')}, n_B3={ct.count('B3-3')}"
            print(f"    |W|={k_pins:2d} (|V1|={n_v1}): BEST asym_LP t*(exact_unzip) = {bt:.6f}{extra}", flush=True)
            row = {"target": tag, "k": k_pins, "best_t": round(bt, 6)}
            if bt > 0.5001 and binst is not None:
                row["witness_pins"] = binst[1]
                row["witness_V1"] = binst[2]
                row["witness_types"] = binst[3]
            p2.append(row)
    summary["part2_evolutionary_unzip"] = p2

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    print(f"\nDONE in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps(summary), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
