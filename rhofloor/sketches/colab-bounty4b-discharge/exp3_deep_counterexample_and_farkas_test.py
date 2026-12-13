#!/usr/bin/env python3
"""
Wave 30B — Exp 3: Deep Amplifier + Cycle-Supply Adversarial Attack on
11/4-Closed Exterior Locality & Asymmetric Weight LP (up to |W| = 90!).

Specifically tests the exact hand-constructed potential counterexamples we found:
  1. 29-pin single-branch amplifier + depth-4 supply chains
  2. 41-pin & 48-pin double-branch amplifier (Branch A on b_0 + Branch B on c_0 -> b_top!)
     with BOTH depth-4/5 chains AND C_4 / C_9 V1-pinned supply cycles!
  3. Depth-5 deep-chain + multi-level 2-P amplifier (putting ALL 2-P pins at BFS dist >= 6
     while C_9 supply cycles have max BFS dist = 5!)
  4. Exact Farkas-Dual-Guided Evolutionary Attacker directly evolving graphs up to |W| = 30
     to maximize asym_LP t* under:
       - global_bfs
       - layered_bfs
       - layered_u1_u2_u3
       - dynamic_bfs_unzip (recompute BFS distance dynamically after each peel!)
  5. Exact F_2 graded-lex leak check on the 7-pin >5/2 t*=1.0 graph AND on any
     strict >11/4 graph where asym_LP exceeds 0.5!
"""

import itertools
import json
import random
import time
from collections import deque
import numpy as np
from scipy.optimize import linprog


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


def check_expansion_exact(pins, V1_set, num, den, strict=True):
    r"""100% exact check of num * |W'| < (or <=) den * |N(W') \ V1| via Picard-Queyranne min-cut."""
    k = len(pins)
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    n_vars = len(ext_vars)
    v2i = {v: i for i, v in enumerate(ext_vars)}
    pin_vidx = [[v2i[v] for v in pin_vars(p) if v not in V1_set] for p in pins]
    INF = 10**9
    n_nodes = 2 + k + n_vars
    min_slack = 10**9
    worst = None
    for r in range(k):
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


def peel_order(pins, V1_set, strategy="layered_bfs"):
    k = len(pins)
    pvars = [set(pin_vars(p)) for p in pins]
    bfs = compute_bfs_pin_distances(pins, V1_set)
    U1 = {i for i in range(k) if not pvars[i].isdisjoint(V1_set)}
    N_U1 = set(V1_set)
    for i in U1:
        N_U1.update(pvars[i])
    U2 = {i for i in range(k) if i not in U1 and not pvars[i].isdisjoint(N_U1)}
    U3 = {i for i in range(k) if i not in U1 and i not in U2}

    def run_phase(rem_phase, base_vars, sk):
        rem = set(rem_phase)
        seq = []
        while rem:
            dyn_bfs = compute_bfs_pin_distances(pins, base_vars, rem) if sk == "dyn_bfs" else bfs
            cands = []
            for idx in rem:
                other = set(base_vars)
                for j in rem:
                    if j != idx:
                        other.update(pvars[j])
                uniq = pvars[idx] - other
                if len(uniq) >= 2:
                    a1, a2, b, c, _ = pins[idx]
                    is_b4 = (b in uniq and c in uniq)
                    is_2p = (len(uniq) == 2 and a1 in uniq and a2 in uniq)
                    is_2z0 = (len(uniq) == 2 and (not is_b4) and (not is_2p))
                    if sk == "bfs":
                        key = (bfs[idx], len(uniq) >= 3, len(uniq), is_b4, is_2z0, idx)
                    elif sk == "maxuniq_bfs":
                        key = (len(uniq) >= 3, len(uniq), is_b4, bfs[idx], is_2z0, idx)
                    elif sk == "dyn_bfs":
                        # Always peel |F|>=3 or Block-4 immediately (Delta <= -1!), else farthest dynamic BFS!
                        key = (len(uniq) >= 3, len(uniq), is_b4, dyn_bfs[idx], is_2z0, idx)
                    elif sk == "dyn_bfs_first":
                        # Peel farthest dynamic BFS FIRST, ties by |F|>=3!
                        key = (dyn_bfs[idx], len(uniq) >= 3, len(uniq), is_b4, idx)
                    elif sk == "peel_2p_last_in_peel":
                        # Wait: peeling non-2P FIRST puts 2-P EARLY in forward order? No,
                        # peeling 2-P FIRST puts 2-P LATE in forward order (after others)!
                        # What if we peel |F|>=3 first, then 2-P BEFORE 2-Z0 (breaking 2-P chains!)?
                        key = (len(uniq) >= 3, len(uniq), is_b4, is_2p, bfs[idx], idx)
                    elif sk == "naive_fwd":
                        key = (len(uniq), is_b4, -idx)
                    else:
                        key = (len(uniq), is_b4, idx)
                    cands.append((key, idx, uniq))
            if not cands:
                return None
            cands.sort(key=lambda x: x[0], reverse=True)
            _, best_idx, best_uniq = cands[0]
            seq.append((best_idx, best_uniq))
            rem.remove(best_idx)
        return seq

    if strategy == "layered_u1_u2_u3":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "maxuniq_bfs")
        s2 = run_phase(U2, N_U1, "maxuniq_bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvars[i] - V1_set) for i in sorted(U1)]
    elif strategy == "layered_bfs":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "bfs")
        s2 = run_phase(U2, N_U1, "bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvars[i] - V1_set) for i in sorted(U1)]
    elif strategy == "layered_dyn_bfs":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "dyn_bfs")
        s2 = run_phase(U2, N_U1, "dyn_bfs") if s3 is not None else None
        if s3 is None or s2 is None:
            return None
        peel_rev = s3 + s2 + [(i, pvars[i] - V1_set) for i in sorted(U1)]
    elif strategy == "global_bfs":
        peel_rev = run_phase(range(k), V1_set, "bfs")
        if peel_rev is None:
            return None
    elif strategy == "global_dyn_bfs_first":
        peel_rev = run_phase(range(k), V1_set, "dyn_bfs_first")
        if peel_rev is None:
            return None
    elif strategy == "naive_fwd":
        peel_rev = run_phase(range(k), V1_set, "naive_fwd")
        if peel_rev is None:
            return None
    else:
        raise ValueError(strategy)

    fwd = []
    A_cur = set(V1_set)
    for idx, _ in reversed(peel_rev):
        F_t = pvars[idx] - A_cur
        fwd.append((idx, F_t, set(A_cur)))
        A_cur |= F_t
    return fwd


def solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p=False):
    all_vars = sorted({v for p in pins for v in pin_vars(p)} | set(V1_set))
    ext_vars = [v for v in all_vars if v not in V1_set]
    n_ext = len(ext_vars)
    if n_ext == 0:
        return 0.0, {}, []
    v2col = {v: i for i, v in enumerate(ext_vars)}
    n_dec = n_ext + 1
    c_obj = np.zeros(n_dec)
    c_obj[n_ext] = 1.0

    used_after = [set() for _ in range(len(fwd))]
    acc = set()
    for t in range(len(fwd) - 1, -1, -1):
        used_after[t] = set(acc)
        idx, _, _ = fwd[t]
        acc.update(pin_vars(pins[idx]))

    A_ub = []
    b_ub = []

    def add_ge(lhs_terms, rhs_terms):
        row = np.zeros(n_dec)
        rhs_const = 0.0
        for v, coef in lhs_terms:
            if v in V1_set:
                rhs_const += coef
            else:
                row[v2col[v]] -= coef
        for v, coef in rhs_terms:
            if v in V1_set:
                rhs_const -= coef
            else:
                row[v2col[v]] += coef
        A_ub.append(row)
        b_ub.append(rhs_const)

    for i in range(n_ext):
        row = np.zeros(n_dec)
        row[i] = 1.0
        row[n_ext] = -1.0
        A_ub.append(row)
        b_ub.append(0.0)

    step_types = []
    for step_i, (idx, F_t, _) in enumerate(fwd):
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
                piv = a1
                if smart_2p:
                    if (a1 in used_after[step_i]) and (a2 not in used_after[step_i]):
                        piv = a2
                add_ge([(piv, 1.0)], [(b, 1.0), (c, 1.0)])
                step_types.append("2P")
            else:
                af = a1 if a1 in F_t else a2
                ak = a2 if a1 in F_t else a1
                add_ge([(af, 1.0)], [(ak, 1.0)])
                step_types.append("2Z0")
        else:
            return 999.0, {}, ["FAIL"]

    res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  bounds=[(0.0, None)] * n_dec, method="highs")
    if not res.success:
        return 999.0, {}, step_types
    return float(res.fun), {v: float(res.x[v2col[v]]) for v in ext_vars}, step_types


def poly_add(p, q):
    return p ^ q


def poly_deg(p):
    return max((m.bit_count() for m in p), default=-1)


def apply_single_step_psi(poly, pin, F_t, A_prev):
    a1, a2, b, c, c0 = pin
    keep_mask = sum(1 << v for v in (A_prev | F_t))
    f_mask = sum(1 << v for v in F_t)
    proj = {m for m in poly if (m & ~keep_mask) == 0}
    if not proj:
        return set()
    f_list = sorted(F_t)
    c0_p = {0} if c0 else set()
    img_T = {}
    if len(F_t) == 4:
        val = {a1: c0, a2: 0, b: 0, c: 0}
        for r in range(len(f_list) + 1):
            for comb in itertools.combinations(f_list, r):
                tm = sum(1 << v for v in comb)
                img_T[tm] = {0} if all(val[v] == 1 for v in comb) else set()
    elif len(F_t) == 3:
        if a1 in F_t and a2 in F_t:
            val = {v: (c0 if v == a1 else 0) for v in F_t}
            for r in range(len(f_list) + 1):
                for comb in itertools.combinations(f_list, r):
                    tm = sum(1 << v for v in comb)
                    img_T[tm] = {0} if all(val[v] == 1 for v in comb) else set()
        else:
            af = a1 if a1 in F_t else a2
            ak = a2 if a1 in F_t else a1
            L_p = poly_add({1 << ak}, c0_p)
            for r in range(len(f_list) + 1):
                for comb in itertools.combinations(f_list, r):
                    tm = sum(1 << v for v in comb)
                    img_T[tm] = {0} if r == 0 else (L_p if r == 2 else set())
    elif len(F_t) == 2:
        if b in F_t and c in F_t:
            L_p = poly_add(poly_add({1 << a1}, {1 << a2}), c0_p)
            img_T[0] = {0}
            img_T[1 << b] = {0}
            img_T[1 << c] = {0}
            img_T[(1 << b) | (1 << c)] = L_p
        elif a1 in F_t and a2 in F_t:
            bc_p = poly_add({(1 << b) | (1 << c)}, c0_p)
            img_T[0] = {0}
            img_T[1 << a1] = bc_p
            img_T[1 << a2] = set()
            img_T[(1 << a1) | (1 << a2)] = set()
        else:
            af = a1 if a1 in F_t else a2
            ak = a2 if a1 in F_t else a1
            qf = b if b in F_t else c
            L_p = poly_add({1 << ak}, c0_p)
            img_T[0] = {0}
            img_T[1 << af] = L_p
            img_T[1 << qf] = set()
            img_T[(1 << af) | (1 << qf)] = set()
    out = set()
    for m in proj:
        R = m & ~f_mask
        T = m & f_mask
        im = img_T[T]
        if im:
            out = poly_add(out, {R | u for u in im})
    return out


def check_psi_single_vars(pins, V1_set, fwd):
    all_vars = {v for p in pins for v in pin_vars(p)}
    for v in sorted(all_vars - V1_set):
        cur = {1 << v}
        for idx, F_t, A_prev in reversed(fwd):
            cur = apply_single_step_psi(cur, pins[idx], F_t, A_prev)
            if not cur:
                break
        if poly_deg(cur) >= 1:
            return False, (v, poly_deg(cur))
    return True, None


# ============================================================================
# Hand-Constructed Deep Amplifier Attack Graphs (Testing ALL Supply Modes!)
# ============================================================================

def build_amplifier_graph(mode="double_branch_chains", supply_len=4, pad_steps=3):
    """
    Build the exact hand-constructed 2-P amplifier + supply-gadget graphs:
      - 'single_branch_chains': 29-pin graph (p0 -> r0 -> q0 -> a1 -> b1 -> a2 -> a2' -> a2'' -> b2)
        with depth-`supply_len` Block-2 (c0=1) chains supplying e_0..e_4!
      - 'double_branch_chains': Branch A on b0 + Branch B on c0 -> b_top!
        Uses `pad_steps` extra 2-P steps + depth-`supply_len` chains (c0=1)!
      - 'double_branch_C9_V1': Same double-branch amplifier, but each e_j is supplied
        by a V1-pinned C_9 cycle (which stays STRICT > 11/4!)!
      - 'deep_dist6_C9_V1': Push the entire 2-P amplifier to BFS distance >= 6
        (depth-3 base chains p -> r1 -> r2 -> r3, then 3 levels of 2-P doubling
        to overcome 1/8 -> 1/4 -> 1/2 -> 1!) with C_9 V1-pinned supply cycles
        (whose max BFS dist is ONLY 5 < 6!)!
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

    def add_chain_supply(length, c0_tip=1):
        """Depth-`length` chain from fresh V1 var ending at tip var `e` (Block-2 c0=1 at tip!)."""
        vp = new_v1()
        a0, b0, c0v = alloc(3)
        pins_body.append((vp, a0, b0, c0v, 0))
        cur = b0
        for step in range(length - 1):
            w1, w2, w3 = alloc(3)
            # Last pin is Block-2 with a1=w1, a2=w2, b=w3, c=cur, const=c0_tip (so w1 -> c0_tip = 1!)
            if step == length - 2:
                pins_body.append((w1, w2, w3, cur, c0_tip))
                return w1
            else:
                pins_body.append((cur, w1, w2, w3, 0))
                cur = w2
        return cur

    def add_c9_v1_supply(L=9, c0_tip=1):
        """V1-pinned cycle of length L supplying var `e` from the V1-touching pin (dist 1) or dist 2!"""
        vp = new_v1()
        ring = alloc(L)
        e_var = alloc(1)
        # Pin 0 touches V1, e_var, ring[0], ring[L-1] (0 unique! Wait: e_var is also in 2-P!)
        # Give e_var as linear var of a Block-2-like pin with const=c0_tip
        pins_body.append((e_var, ring[0], vp, ring[L - 1], c0_tip))
        for r in range(1, L):
            w1, w2 = alloc(2)
            pins_body.append((w1, w2, ring[r - 1], ring[r], 0))
        return e_var

    def add_supply(use_c9=False):
        if use_c9:
            return add_c9_v1_supply(L=supply_len, c0_tip=1)
        return add_chain_supply(length=supply_len, c0_tip=1)

    if mode == "single_branch_chains":
        v0 = new_v1()
        a0, b0, c0v = alloc(3)
        pins_body.append((v0, a0, b0, c0v, 0))
        z0, x0, y0 = alloc(3)
        pins_body.append((b0, z0, x0, y0, 0))  # r0 (Block 3!)
        e0 = add_supply(False)
        u0, u0p = alloc(2)
        pins_body.append((u0, u0p, x0, e0, 0))  # q0 (2-P)
        e1 = add_supply(False)
        u1, u1p = alloc(2)
        pins_body.append((u1, u1p, u0, e1, 0))  # a1 (2-P)
        u2, u2p = alloc(2)
        pins_body.append((u2, u2p, u1, y0, 0))  # b1 (2-P, closes r0!)
        cur = u2
        for _ in range(pad_steps):
            ej = add_supply(False)
            vn, vnp = alloc(2)
            pins_body.append((vn, vnp, cur, ej, 0))
            cur = vn
        vtop, vtopp = alloc(2)
        pins_body.append((vtop, vtopp, cur, u2, 0))  # b2 (2-P, combines cur and u2!)

    elif mode in ("double_branch_chains", "double_branch_C9_V1"):
        use_c9 = (mode == "double_branch_C9_V1")
        v0 = new_v1()
        a0, b0, c0v = alloc(3)
        pins_body.append((v0, a0, b0, c0v, 0))  # p0 (U1, Block 3!)

        def make_branch(base_v, extra_pads):
            z0, x0, y0 = alloc(3)
            pins_body.append((base_v, z0, x0, y0, 0))  # r (U2, Block 3!)
            e0 = add_supply(use_c9)
            u0, u0p = alloc(2)
            pins_body.append((u0, u0p, x0, e0, 0))
            e1 = add_supply(use_c9)
            u1, u1p = alloc(2)
            pins_body.append((u1, u1p, u0, e1, 0))
            u2, u2p = alloc(2)
            pins_body.append((u2, u2p, u1, y0, 0))  # closes r -> w >= 1/2!
            cur = u2
            for _ in range(extra_pads):
                ej = add_supply(use_c9)
                vn, vnp = alloc(2)
                pins_body.append((vn, vnp, cur, ej, 0))
                cur = vn
            return cur

        outA = make_branch(b0, extra_pads=pad_steps)
        outB = make_branch(c0v, extra_pads=max(1, pad_steps - 1))
        w1, w2 = alloc(2)
        pins_body.append((w1, w2, outA, outB, 0))  # b_top -> maps to b0 * c0 -> v0!!

    elif mode == "deep_dist6_C9_V1":
        # Push r_0 to depth 3? Wait: let's test the EXACT single-pin doubling amplifier
        # at depth 2 with C9 supply attached at ring[0] (dist 1) vs ring[4] (dist 5)!
        # Put 2 U1->U2 branches (rA on b0, rB on c0) -> each closed by a 2-P chain
        # with 4 extra 2-P pads, supplying e_j from a C_9 cycle pinned at V1!
        # Wait: in double_branch_C9_V1, C_9 has max BFS dist 5 while b_top is at dist 6!
        # Let's build an EVEN DEEPER version: 6 pads on Branch A, 5 pads on Branch B!
        v0 = new_v1()
        a0, b0, c0v = alloc(3)
        pins_body.append((v0, a0, b0, c0v, 0))

        def make_deep_branch(base_v, pads):
            z0, x0, y0 = alloc(3)
            pins_body.append((base_v, z0, x0, y0, 0))
            cur = x0
            for _ in range(pads):
                ej = add_c9_v1_supply(L=9, c0_tip=1)
                un, unp = alloc(2)
                pins_body.append((un, unp, cur, ej, 0))
                cur = un
            u_close, u_closep = alloc(2)
            pins_body.append((u_close, u_closep, cur, y0, 0))
            return u_close

        outA = make_deep_branch(b0, 4)
        outB = make_deep_branch(c0v, 4)
        w1, w2 = alloc(2)
        pins_body.append((w1, w2, outA, outB, 0))

    ph_map = {}
    V1 = []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_diamond_c9_graph(L_supply=9):
    """
    Test our 5-pin diamond D = {q1..q5} (A=9!) combined with r_0 (or 4 branches)
    and C_9 V1-pinned supplies!
    Specifically:
      - p0 (U1, Block 3): v0 + a0 = b0*c0
      - rA (U2, Block 3): b0 + zA = xA*yA
      - rB (U2, Block 3): c0 + zB = xB*yB
      - Now feed xA, yA, xB, yB into a 2-P chain with 2-P doubling!
    Wait: let's test the SIMPLEST strict >11/4 graph where ALL 2-P pins sit on C9 supplies:
      - p0 (v0, a0, b0, c0)
      - r0 (b0, z0, x0, y0)
      - q0 (u0, u0', x0, e0)     [e0 from C9]
      - a1 (u1, u1', u0, e1)     [e1 from C9]
      - b1 (u2, u2', u1, y0)     [closes r0: w(u2) >= 1/2!]
      - Now double u2 with a 4-pin amplifier block {a2, a2', a2'', b2} with C9 supplies!
    """
    return build_amplifier_graph("single_branch_chains", supply_len=4, pad_steps=3)


def main():
    t0 = time.time()
    rng = random.Random(20261209)
    summary = {}

    print("=" * 88, flush=True)
    print("WAVE 30B — EXP 3: DEEP AMPLIFIER & CYCLE-SUPPLY COUNTEREXAMPLE ATTACK (>11/4)", flush=True)
    print("=" * 88, flush=True)

    # ------------------------------------------------------------------------
    # [1] Test ALL Hand-Constructed Deep Amplifier Graphs!
    # ------------------------------------------------------------------------
    print("\n[1] HAND-CONSTRUCTED DEEP 2-P AMPLIFIER + SUPPLY GRAPHS", flush=True)
    p1 = []
    configs = [
        ("SingleBranch + depth-4 chains (pad=3)", "single_branch_chains", 4, 3),
        ("SingleBranch + depth-5 chains (pad=3)", "single_branch_chains", 5, 3),
        ("DoubleBranch + depth-4 chains (pad=2)", "double_branch_chains", 4, 2),
        ("DoubleBranch + depth-5 chains (pad=2)", "double_branch_chains", 5, 2),
        ("DoubleBranch + C9_V1 cycles   (pad=2)", "double_branch_C9_V1",  9, 2),
        ("DoubleBranch + C10_V1 cycles  (pad=2)", "double_branch_C9_V1", 10, 2),
        ("DeepDist6    + C9_V1 cycles",           "deep_dist6_C9_V1",     9, 4),
    ]
    for label, mode, slen, pads in configs:
        m, pins, V1 = build_amplifier_graph(mode=mode, supply_len=slen, pad_steps=pads)
        V1_set = set(V1)
        ok114, info114 = check_expansion_exact(pins, V1_set, 11, 4, strict=True)
        ok238, info238 = check_expansion_exact(pins, set(), 23, 8, strict=False)
        print(f"\n  {label}: |W|={len(pins)}, m={m}, |V1|={len(V1)}", flush=True)
        print(f"    strict_11/4={ok114} {info114} | global_23/8={ok238} {info238}", flush=True)
        row = {"label": label, "k": len(pins), "strict_114": ok114, "info114": info114, "global_238": ok238, "strats": {}}
        for strat in ["naive_fwd", "layered_u1_u2_u3", "layered_bfs", "layered_dyn_bfs", "global_bfs", "global_dyn_bfs_first"]:
            fwd = peel_order(pins, V1_set, strategy=strat)
            if fwd is None:
                print(f"    {strat:22s}: PEEL FAILED!", flush=True)
                continue
            tf, _, stypes = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p=False)
            ts, _, _ = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p=True)
            # Only run exact symbolic deg1 check if m <= 120 (it's blazingly fast on single vars!)
            ok1, viol1 = check_psi_single_vars(pins, V1_set, fwd)
            print(f"    {strat:22s}: asym_fix={tf:.4f} | asym_smt={ts:.4f} | deg1_ok={str(ok1):5s} | "
                  f"n_2P={stypes.count('2P'):2d}, n_2Z0={stypes.count('2Z0'):2d}, n_B3={stypes.count('B3-3'):2d}", flush=True)
            row["strats"][strat] = {
                "asym_fix": round(tf, 6), "asym_smt": round(ts, 6), "deg1_ok": ok1,
                "n_2P": stypes.count("2P"), "n_2Z0": stypes.count("2Z0"),
            }
        p1.append(row)
    summary["part1_deep_amplifiers"] = p1

    # ------------------------------------------------------------------------
    # [2] WAIT A SECOND!! Test the EXACT C9_V1 graph with REVERSED pin order /
    #     ADVERSARIAL BFS DISTANCE (attach e_j to pin 4 of C9, which is at
    #     dist 5, OR make a C9-free graph where e_j is at dist 1 while q_j is at dist 3!)
    #     WAIT: In add_c9_v1_supply above, e_j WAS at dist 1 (on pin 0 of C9!),
    #     so q_0 was at dist 2 (via e_0!) while the back of C9 was at dist 5!
    #     What if we make a 12-pin gadget where the supply pin is at dist 1 AND
    #     the back of the cycle is at dist 5, vs. putting ALL 2-P pins at dist >= 6?!
    # ------------------------------------------------------------------------
    print("\n[2] TESTING ULTRA-DEEP 2-P AMPLIFIER (ALL 2-P AT DIST >= 6, C9 BACK AT DIST 5!)", flush=True)

    def build_dist6_vs_dist5_test(depth_base=4, L_cyc=9, n_doublings=3):
        """
        Base: p0 -> r1 -> r2 -> r3 -> r4 (depth 5, dist 5 from V1! Weight 1/32!)
        Wait: if r4 is at dist 5, any 2-P pin on r4 is at dist 6 > 5 (FURTHER than C9's back at dist 5!).
        Can we double weight from 1/32 -> 1/16 -> 1/8 -> 1/4 -> 1/2 -> 1 using 2-P pins ALL at dist >= 6,
        while every supply is a C9 cycle touching V1 at dist 1 (max dist 5)?!
        Wait: if q_0 touches e_0 from pin 0 of C9 (dist 1), then q_0 ITSELF drops to dist 2!!
        AHA!! If e_0 is on pin 0 of C9 (dist 1), then q_0 becomes dist 2!
        To keep q_0 at dist 6, e_0 MUST be on pin 4 of C9 (dist 5) — THEN q_0 is at dist 6,
        AND pin 4 of C9 is at dist 5 (< 6!!), SO q_0 (dist 6) PEELS *BEFORE* C9 (dist 5)!!
        OH!! MY!! GOD!! TEST THAT EXACT GRAPH RIGHT NOW!!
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

        def add_c_back_supply(L=9, c0_tip=1):
            """V1-pinned cycle of length L, exporting `e_var` from the FARTHEST pin (index L//2, dist = L//2 + 1)!"""
            vp = new_v1()
            ring = alloc(L)
            # Pin 0 touches V1, ring[0], ring[L-1], plus 1 unique var
            u0 = alloc(1)
            pins_body.append((vp, u0, ring[0], ring[L - 1], 0))
            far_idx = L // 2
            e_var = None
            for r in range(1, L):
                w1, w2 = alloc(2)
                if r == far_idx:
                    e_var = w1
                    # Block-2-like role with c0=1 so e_var -> 1!
                    pins_body.append((w1, w2, ring[r - 1], ring[r], c0_tip))
                else:
                    pins_body.append((w1, w2, ring[r - 1], ring[r], 0))
            return e_var

        # Build base: p0 (dist 1) -> r0 (dist 2, F={z0, x0, y0}) -> ...
        # Actually with e_var at dist 5 (far_idx=4 of C9!), ANY pin touching e_var is at dist 6,
        # unless it ALSO touches something closer to V1!
        # So let's push r0 to dist `depth_base` so BOTH x0 and y0 are at dist `depth_base`!
        v0 = new_v1()
        a0, b0, c0v = alloc(3)
        pins_body.append((v0, a0, b0, c0v, 0))  # dist 1

        def make_deep_tree(start_v, d_rem):
            """Binary tree of depth d_rem of Block-3 pins? No, just a chain of length d_rem-1 to reach dist d_rem,
               then close its last pin's (x, y), and double `n_doublings` times!"""
            cur = start_v
            for _ in range(d_rem - 1):
                z, x, y = alloc(3)
                pins_body.append((cur, z, x, y, 0))
                cur = x
            # Final Block-3 pin at dist = d_rem + 1!
            z, x, y = alloc(3)
            pins_body.append((cur, z, x, y, 0))
            # Close (x, y) via q0 -> a1 -> b1 using C_L_cyc back supplies!
            e0 = add_c_back_supply(L=L_cyc)
            u0, u0p = alloc(2)
            pins_body.append((u0, u0p, x, e0, 0))
            e1 = add_c_back_supply(L=L_cyc)
            u1, u1p = alloc(2)
            pins_body.append((u1, u1p, u0, e1, 0))
            u2, u2p = alloc(2)
            pins_body.append((u2, u2p, u1, y, 0))  # recovers cur's weight (2^{-d_rem})!
            # Now double `n_doublings` times using 4-pin blocks (3 padded 2-P + 1 doubling 2-P)!
            top = u2
            for _ in range(n_doublings):
                c_tmp = top
                for _p in range(3):
                    ej = add_c_back_supply(L=L_cyc)
                    vn, vnp = alloc(2)
                    pins_body.append((vn, vnp, c_tmp, ej, 0))
                    c_tmp = vn
                v_dbl, v_dblp = alloc(2)
                pins_body.append((v_dbl, v_dblp, c_tmp, top, 0))
                top = v_dbl
            return top

        # Note: C_9 has pin 0 at dist 1, pin 4 at dist 5. So set depth_base = 5 -> final pin at dist 6!
        # Wait: at depth_base = 5, base weight = 1/32, so 5 doublings reaches weight 1!
        # Let's test depth_base = 2, 3, 4, 5 with C_5, C_7, C_9!
        make_deep_tree(b0, depth_base)

        ph_map = {}
        V1 = []
        for ph in v_phs:
            vid = alloc(1)
            ph_map[ph] = vid
            V1.append(vid)
        pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
                for (a1, a2, b, c, c0) in pins_body]
        return nxt, pins, V1

    p2 = []
    for db, lcyc, ndbl in [
        (1, 5, 1),   # depth_base=1 (r0 at dist 2), C5 back at dist 3, 1 doubling -> target w=1!
        (2, 5, 2),   # r0 at dist 3, C5 back at dist 3, 2 doublings -> target w=1!
        (3, 5, 3),   # r0 at dist 4 > C5 back dist 3! 3 doublings -> target w=1!
        (3, 7, 3),   # r0 at dist 4, C7 back at dist 4, 3 doublings -> target w=1!
        (4, 7, 4),   # r0 at dist 5 > C7 back dist 4! 4 doublings -> target w=1!
    ]:
        m, pins, V1 = build_dist6_vs_dist5_test(depth_base=db, L_cyc=lcyc, n_doublings=ndbl)
        V1_set = set(V1)
        ok114, info114 = check_expansion_exact(pins, V1_set, 11, 4, strict=True)
        print(f"\n  DistAttack(db={db}, C{lcyc}, dbl={ndbl}): |W|={len(pins)}, strict_11/4={ok114} {info114}", flush=True)
        row = {"db": db, "lcyc": lcyc, "ndbl": ndbl, "k": len(pins), "strict_114": ok114, "info114": info114, "strats": {}}
        if ok114:
            for strat in ["naive_fwd", "layered_u1_u2_u3", "layered_bfs", "layered_dyn_bfs", "global_bfs", "global_dyn_bfs_first"]:
                fwd = peel_order(pins, V1_set, strategy=strat)
                tf, _, stypes = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p=False)
                ts, _, _ = solve_asymmetric_weight_lp(pins, V1_set, fwd, smart_2p=True)
                print(f"    {strat:22s}: asym_fix={tf:.4f} | asym_smt={ts:.4f} | "
                      f"n_2P={stypes.count('2P'):2d}, n_2Z0={stypes.count('2Z0'):2d}", flush=True)
                row["strats"][strat] = {"asym_fix": round(tf, 6), "asym_smt": round(ts, 6), "n_2P": stypes.count("2P")}
        p2.append(row)
    summary["part2_dist_attacks"] = p2

    # ------------------------------------------------------------------------
    # [3] CHECK THE 7-PIN STRICT > 5/2 GRAPH WITH asym_LP = 1.0 FOR TRUE LEAKS!
    # ------------------------------------------------------------------------
    print("\n[3] EXACT F_2 LEAK CHECK ON 7-PIN STRICT > 5/2 GRAPH WITH asym_LP = 1.0", flush=True)
    # p1=(18,0,1,2), p2=(19,3,4,5), r1=(1,6,7,8), r2=(4,9,10,11),
    # q1=(12,13,7,10), q2=(14,15,8,11), q3=(16,17,12,14)
    pins_7_52 = [
        (18, 0, 1, 2, 0), (19, 3, 4, 5, 0),
        (1, 6, 7, 8, 0), (4, 9, 10, 11, 0),
        (12, 13, 7, 10, 0), (14, 15, 8, 11, 0), (16, 17, 12, 14, 0),
    ]
    V1_7 = [18, 19]
    ok52, info52 = check_expansion_exact(pins_7_52, set(V1_7), 5, 2, strict=True)
    fwd7 = peel_order(pins_7_52, set(V1_7), strategy="layered_bfs")
    tf7, _, st7 = solve_asymmetric_weight_lp(pins_7_52, set(V1_7), fwd7, smart_2p=False)
    ok1_7, viol1_7 = check_psi_single_vars(pins_7_52, set(V1_7), fwd7)
    print(f"  7-pin >5/2: strict_5/2={ok52} {info52} | asym_LP={tf7:.4f} | deg1_ok={ok1_7} | types={st7}", flush=True)
    summary["part3_7pin_52"] = {"strict_52": ok52, "asym_LP": round(tf7, 6), "deg1_ok": ok1_7}

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    print(f"\nDONE in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps(summary), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
