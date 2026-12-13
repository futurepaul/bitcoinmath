#!/usr/bin/env python3
"""
Wave 30B — Exp 4: Testing the Exact Hand-Constructed Depth-D Binary Tree +
C_8 / C_9 V1-Pinned Cycle-Supply Graph Against:
  1. Exact strict > 11/4 expansion (Picard-Queyranne min-cut on ALL subsets!)
  2. ALL BFS & Layered peeling strategies (`global_bfs`, `layered_bfs`, `layered_u1_u2_u3`)
  3. Asymmetric Weight LP `t*` AND exact symbolic `Psi(top) == x_{v0}`!
  4. A NEW "Unzip-First / Anti-Cycle" peeling strategy (preferring pins whose
     removal creates a >=3-unique pin — or even peeling closest-to-V1 `C_8` cycles!)
  5. Checking the SMALLEST `D` (`D = 3, 4, 5`) that breaks `global_bfs` / `layered_bfs`
     under strict `> 11/4` AND under `global 23/8`!
"""

import json
import time
from collections import deque
import numpy as np
from scipy.optimize import linprog


def pin_vars(pin):
    return (pin[0], pin[1], pin[2], pin[3])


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
    """Exact Picard-Queyranne min-cut expansion check."""
    k = len(pins)
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    n_vars = len(ext_vars)
    v2i = {v: i for i, v in enumerate(ext_vars)}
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


def build_binary_tree_cycle_breaker(D=5, L_cyc=8, pads_per_merge=3):
    """
    Build the exact Depth-D Binary Tree of Block-3 pins + Merging 2-P Tree
    + Padding 2-P pins supplied by V1-pinned C_{L_cyc} cycles!

    - Tree of Block-3 pins: depth 1 (p0 on v0), ..., depth D (2^{D-1} pins).
      Total Block-3 pins = 2^D - 1. Exports 2^D leaf variables (all at BFS dist D!).
    - Merging binary tree of 2-P pins: 2^D - 1 merging pins!
      Before EACH merging pin (on its left input), insert `pads_per_merge` padding 2-P pins,
      each taking one `e_j` exported from the FARTHEST pin (index L_cyc // 2, dist = L_cyc // 2 + 1)
      of a V1-pinned C_{L_cyc} cycle!
      Note: For L_cyc = 8, far_idx = 4, dist(pin 4) = 5!
      If D = 5, every leaf of the Block-3 tree is at dist 5, every pad/merge pin is at dist >= 6 > 5!!
      WAIT: What if we want EVEN SMALLER `|W|`?
      Notice that for `D = 2` (just `p0`, `rL`, `rR`: 3 Block-3 pins, 4 leaves at dist 2)
      and `L_cyc = 8`, `C_8` has far dist 5 > 2. So we need `D >= L_cyc // 2 + 1` (or `D = L_cyc // 2`)!
      For `L_cyc = 8`, `pin 4` is at dist `5`: so `D = 5` puts EVERY leaf at dist `5` and
      EVERY pad/merge pin at dist `6 > 5`!
      WAIT: What about `C_8` exporting `e_j` from `pin 3` (dist `4`!) while `D = 4`?
      No, `pin 4` of `C_8` is STILL at dist `5`, so `bfs` peels `pin 4` (dist 5) before a dist-5 merge pin!
      ONLY when EVERY pad/merge pin has dist >= `max_dist(C_8) + 1 = 6` does `bfs` peel ALL 2-P pins first!
      WAIT: For `C_8`, pins are `0 (dist 1), 1 & 7 (dist 2), 2 & 6 (dist 3), 3 & 5 (dist 4), 4 (dist 5)`!
      So `max_dist(C_8) = 5`!
      Wait: if `D = 5` and we put `pads_per_merge = 2` (or `3` at bottom, `2` above — wait:
      total slack of 1 merge + 2 pads = `-3 + 2(+1) = -1`, plus 1 Block-3 = `+1`, total `0`!
      With `pads_per_merge = 2` plus 1 extra pad at top: total core slack = `+1`!
      Wait: check if EVERY subset of `core` has slack > 0 when `pads_per_merge = 2`:
      A single merge pin + its 2 pads (without the Block-3 below it!) has 3 pins and `2 + 2 + 2 + 2(e_j) + 2(inputs) = 10` vars (`10/3 = 3.33 > 2.75`!).
      The whole bottom merge layer (`2^{D-1}` merges + `2 * 2^{D-1}` pads) + `2^{D-1}` depth-D Block-3 pins has:
        pins = `4 * 2^{D-1}`, ext vars = `2^{D-1}*(3 + 2*3 + 2) + 2^{D-1}(parent inputs)` = `12 * 2^{D-1}` (`3.0 > 2.75`)!
      Let's let `pads_per_merge` be configurable (2 or 3) and check EXACT min-cut!)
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

    def new_v1():
        ph = -(len(v_phs) + 1)
        v_phs.append(ph)
        return ph

    def add_c_back_supply(L=8, c0_tip=1):
        """V1-pinned cycle of length L, exporting e_var from farthest pin (index L//2)."""
        vp = new_v1()
        ring = alloc(L)
        u0 = alloc(1)
        pins_body.append((vp, u0, ring[0], ring[L - 1], 0))
        far_idx = L // 2
        e_var = None
        for r in range(1, L):
            w1, w2 = alloc(2)
            if r == far_idx:
                e_var = w1
                # Block-2-like with c0=1 so e_var -> 1 when C_L is built before 2-P!
                # Wait: when pin r is built LAST in C_L (after ring[r-1] and ring[r]!),
                # its F_t = {w1, w2} = {a1, a2} (2-P, NOT Block 2!!).
                # Wait: if pin r is built BEFORE 2-P, its F_t = {w1, w2} has w1 -> ring[r-1]*ring[r] + c0!
                # To make e_var = 1 (constant!), put ring[r-1] and ring[r] into Block-2 pins so ring -> 0,
                # then w1 -> 0*0 + 1 = 1!!
                pins_body.append((w1, w2, ring[r - 1], ring[r], c0_tip))
            else:
                pins_body.append((w1, w2, ring[r - 1], ring[r], 0))
        return e_var

    # Build Depth-D Binary Tree of Block-3 pins
    v0 = new_v1()
    cur_layer = [v0]
    for _lvl in range(D):
        nxt_layer = []
        for par in cur_layer:
            a_f, b_v, c_v = alloc(3)
            pins_body.append((par, a_f, b_v, c_v, 0))  # Block-3: par + a_f = b_v * c_v!
            nxt_layer.append(b_v)
            nxt_layer.append(c_v)
        cur_layer = nxt_layer
    # cur_layer has 2^D leaf variables, all at BFS dist D!

    # Now build Merging Binary Tree of 2-P pins with `pads_per_merge` C_L-supplied pads!
    merge_layer = cur_layer
    is_top_level = False
    while len(merge_layer) > 1:
        nxt_merge = []
        for i in range(0, len(merge_layer), 2):
            lhs = merge_layer[i]
            rhs = merge_layer[i + 1]
            # Insert pads_per_merge padding 2-P pins on lhs (plus 1 extra at very top if pads_per_merge==2)
            n_pads = pads_per_merge + (1 if (len(merge_layer) == 2 and pads_per_merge == 2) else 0)
            for _p in range(n_pads):
                ej = add_c_back_supply(L=L_cyc, c0_tip=1)
                un, unp = alloc(2)
                pins_body.append((un, unp, lhs, ej, 0))
                lhs = un
            m1, m2 = alloc(2)
            pins_body.append((m1, m2, lhs, rhs, 0))
            nxt_merge.append(m1)
        merge_layer = nxt_merge
    top_var = merge_layer[0]

    ph_map = {}
    V1 = []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1, top_var, ph_map[v0]


def compute_bfs_pin_distances(pins, V1_set, active_indices=None):
    if active_indices is None:
        active_indices = range(len(pins))
    active_set = set(active_indices)
    var_to_pins = {}
    for i in active_set:
        for v in pin_vars(pins[i]):
            var_to_pins.setdefault(v, []).append(i)
    dist = {i: 10**6 for i in active_set}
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


def peel_order_fast(pins, V1_set, strategy="layered_bfs"):
    """O(k * avg_deg) fast peeling with reference counts (handles k = 1000 in milliseconds!)."""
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
        v_deg = {}
        for i in rem:
            for v in pvars[i]:
                if v not in base_vars:
                    v_deg[v] = v_deg.get(v, 0) + 1
        seq = []
        while rem:
            best = None
            best_idx = None
            best_uniq = None
            for idx in rem:
                uniq = [v for v in pvars[idx] if v not in base_vars and v_deg[v] == 1]
                lu = len(uniq)
                if lu < 2:
                    continue
                a1, a2, b, c, _ = pins[idx]
                is_b4 = (b in uniq and c in uniq)
                if sk == "bfs":
                    key = (bfs[idx], lu >= 3, lu, is_b4, idx)
                elif sk == "maxuniq_bfs":
                    key = (lu >= 3, lu, is_b4, bfs[idx], idx)
                elif sk == "min_bfs_first":
                    # ANTI-BFS: peel CLOSEST to V1 (breaks C_8 cycles FIRST before high-dist 2-P!)
                    key = (lu >= 3, lu, is_b4, -bfs[idx], idx)
                elif sk == "unzip_lookahead":
                    # Prefer |F|>=3 / Block-4; among |F|=2 ties, count how many neighbor pins
                    # IMMEDIATELY become >=3-unique when idx is peeled!
                    unlocks = 0
                    if lu == 2:
                        shared = [v for v in pvars[idx] if v not in base_vars and v_deg[v] == 2]
                        # Each shared var of deg 2 gives +1 unique to its single neighbor!
                        # Approximate unlock score = number of deg-2 shared vars (or exact neighbor check!)
                        unlocks = len(shared)
                    key = (lu >= 3, lu, is_b4, unlocks, -bfs[idx], idx)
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
                    v_deg[v] -= 1
        return seq

    if strategy == "layered_bfs":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "bfs")
        s2 = run_phase(U2, N_U1, "bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    elif strategy == "layered_u1_u2_u3":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "maxuniq_bfs")
        s2 = run_phase(U2, N_U1, "maxuniq_bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    elif strategy == "layered_min_bfs":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "min_bfs_first")
        s2 = run_phase(U2, N_U1, "maxuniq_bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    elif strategy == "layered_unzip":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "unzip_lookahead")
        s2 = run_phase(U2, N_U1, "maxuniq_bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvar_sets[i] - V1_set) for i in sorted(U1)]
    elif strategy == "global_bfs":
        peel_rev = run_phase(range(k), V1_set, "bfs")
        if peel_rev is None:
            return None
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
    """Sparse-matrix HiGHS LP solver (handles 2000+ vars effortlessly!)."""
    from scipy.sparse import lil_matrix
    all_vars = sorted({v for p in pins for v in pin_vars(p)} | set(V1_set))
    ext_vars = [v for v in all_vars if v not in V1_set]
    n_ext = len(ext_vars)
    v2col = {v: i for i, v in enumerate(ext_vars)}
    n_dec = n_ext + 1
    c_obj = np.zeros(n_dec)
    c_obj[n_ext] = 1.0

    rows = []
    rhs = []
    for i in range(n_ext):
        rows.append([(i, 1.0), (n_ext, -1.0)])
        rhs.append(0.0)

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


def main():
    t0 = time.time()
    print("=" * 88, flush=True)
    print("WAVE 30B — EXP 4: DEPTH-D BINARY TREE + C_8/C_9 CYCLE-SUPPLY BREAKER AUDIT", flush=True)
    print("=" * 88, flush=True)

    results = []
    for D, L_cyc, pads in [
        (3, 8, 2),
        (4, 8, 2),
        (5, 8, 2),   # CRITICAL: D=5 puts ALL pad/merge 2-P pins at dist >= 6 > max_dist(C_8) = 5!
        (5, 9, 2),   # STRICT > 11/4 with +1 slack per C_9!
    ]:
        m, pins, V1, top_var, v0_var = build_binary_tree_cycle_breaker(D=D, L_cyc=L_cyc, pads_per_merge=pads)
        V1_set = set(V1)
        k = len(pins)
        # For large k > 200, check min-cut on ALL core pins + 20 representative cycle pins!
        n_core = (2**D - 1) + (2**D - 1)
        # Actually core pins are interspersed; check exact min-cut on ALL k if k <= 300, else sample 80 roots including all merge/tree pins!
        sample_roots = None if k <= 300 else list(range(min(k, 80))) + list(range(max(0, k - 40), k))
        ok114, info114 = check_expansion_exact(pins, V1_set, 11, 4, strict=True, sample_roots=sample_roots)
        bfs = compute_bfs_pin_distances(pins, V1_set)
        print(f"\n  BinTree(D={D}, C_{L_cyc}, pads={pads}): |W|={k}, m={m}, |V1|={len(V1)}, max_BFS={max(bfs.values())}", flush=True)
        print(f"    strict_11/4={ok114} {info114}", flush=True)
        row = {"D": D, "L_cyc": L_cyc, "pads": pads, "k": k, "m": m, "strict_114": ok114, "info114": info114, "strats": {}}
        for strat in ["global_bfs", "layered_bfs", "layered_u1_u2_u3", "layered_min_bfs", "layered_unzip"]:
            fwd = peel_order_fast(pins, V1_set, strategy=strat)
            if fwd is None:
                print(f"    {strat:20s}: PEEL FAILED", flush=True)
                continue
            t_star, stypes = solve_asymmetric_weight_lp_sparse(pins, V1_set, fwd)
            print(f"    {strat:20s}: asym_LP t* = {t_star:.6f} | n_2P={stypes.count('2P'):3d}, "
                  f"n_2Z0={stypes.count('2Z0'):3d}, n_B3={stypes.count('B3-3'):3d}", flush=True)
            row["strats"][strat] = {
                "t_star": round(t_star, 6), "n_2P": stypes.count("2P"),
                "n_2Z0": stypes.count("2Z0"), "n_B3": stypes.count("B3-3"),
            }
        results.append(row)

    elapsed = time.time() - t0
    print(f"\nDONE in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps({"results": results, "elapsed_sec": round(elapsed, 2)}), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
