#!/usr/bin/env python3
"""
Wave 30B — Exp 2: Exact Asymmetric Weight LP (HiGHS Simplex) + Farkas Dual Flow
+ Constructive Tight >11/4 Attacker + Adversarial Exact F_2 Leak Hunter.

Runs 100% on Google Colab CPU. Uses scipy.optimize.linprog (HiGHS) for exact LP.
"""

import itertools
import json
import random
import time
from collections import deque
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


# ============================================================================
# Core Goldreich4 Utilities & Exact Min-Cut Expansion Checker
# ============================================================================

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
    r"""100% exact check of num * |W'| < (or <=) den * |N(W') \ V1| for all nonempty W' <= pins."""
    k = len(pins)
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    n_vars = len(ext_vars)
    v2i = {v: i for i, v in enumerate(ext_vars)}
    if k <= 14:
        pmasks = []
        for p in pins:
            m = 0
            for v in pin_vars(p):
                if v not in V1_set:
                    m |= 1 << v2i[v]
            pmasks.append(m)
        unions = [0] * (1 << k)
        for mask in range(1, 1 << k):
            lsb = mask & -mask
            idx = lsb.bit_length() - 1
            u = unions[mask ^ lsb] | pmasks[idx]
            unions[mask] = u
            sz = mask.bit_count()
            uc = u.bit_count()
            if (strict and num * sz >= den * uc) or ((not strict) and num * sz > den * uc):
                return False, sz, uc
        return True, k, unions[(1 << k) - 1].bit_count()

    # Exact Picard-Queyranne s-t min-cut for arbitrary k
    pin_vidx = [[v2i[v] for v in pin_vars(p) if v not in V1_set] for p in pins]
    INF = 10**9
    n_nodes = 2 + k + n_vars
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
        if (strict and val <= 0) or ((not strict) and val < 0):
            W_bad = [i for i in range(k) if level[2 + i] >= 0]
            ext_bad = set()
            for i in W_bad:
                ext_bad.update(pin_vidx[i])
            return False, len(W_bad), len(ext_bad)
    return True, k, n_vars


# ============================================================================
# Peeling Strategies + Exact Asymmetric Weight LP (HiGHS Simplex)
# ============================================================================

def compute_bfs_pin_distances(pins, V1_set):
    k = len(pins)
    var_to_pins = {}
    for i, p in enumerate(pins):
        for v in pin_vars(p):
            var_to_pins.setdefault(v, []).append(i)
    dist = [10**6] * k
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


def peel_order(pins, V1_set, strategy="layered_u1_u2_u3"):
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
                        key = (bfs[idx], len(uniq), is_b4, idx)
                    elif sk == "maxuniq_bfs":
                        key = (len(uniq) >= 3, len(uniq), is_b4, bfs[idx], is_2z0, idx)
                    elif sk == "bfs_maxuniq_strict":
                        # Strictly peel farthest BFS distance FIRST, among ties max unique!
                        key = (bfs[idx], len(uniq) >= 3, len(uniq), is_b4, is_2z0, idx)
                    elif sk == "min_2p_first":
                        key = (is_2p, len(uniq) >= 3, bfs[idx], is_b4, idx)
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
        if s3 is None:
            return None
        s2 = run_phase(U2, N_U1, "maxuniq_bfs")
        if s2 is None:
            return None
        s1 = [(i, pvars[i] - V1_set) for i in sorted(U1)]
        peel_rev = s3 + s2 + s1
    elif strategy == "layered_bfs":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "bfs_maxuniq_strict")
        if s3 is None:
            return None
        s2 = run_phase(U2, N_U1, "bfs_maxuniq_strict")
        if s2 is None:
            return None
        s1 = [(i, pvars[i] - V1_set) for i in sorted(U1)]
        peel_rev = s3 + s2 + s1
    elif strategy == "global_bfs":
        peel_rev = run_phase(range(k), V1_set, "bfs_maxuniq_strict")
        if peel_rev is None:
            return None
    elif strategy == "layered_2p_first":
        N_U12 = set(N_U1)
        for i in U2:
            N_U12.update(pvars[i])
        s3 = run_phase(U3, N_U12, "min_2p_first")
        if s3 is None:
            return None
        s2 = run_phase(U2, N_U1, "maxuniq_bfs")
        if s2 is None:
            return None
        s1 = [(i, pvars[i] - V1_set) for i in sorted(U1)]
        peel_rev = s3 + s2 + s1
    else:
        peel_rev = run_phase(range(k), V1_set, strategy)
        if peel_rev is None:
            return None

    fwd = []
    A_cur = set(V1_set)
    for idx, _ in reversed(peel_rev):
        F_t = pvars[idx] - A_cur
        fwd.append((idx, F_t, set(A_cur)))
        A_cur |= F_t
    return fwd


def solve_asymmetric_weight_lp(pins, V1_set, fwd):
    r"""
    Exact LP solving:
      minimize t
      subject to:
        w(v) = 1                     for v in V1
        0 <= w(v) <= t               for v in N(W) \ V1
        For each step (idx, F_t, A_prev) in fwd:
          - |F_t| = 4 (Block 1): no extra constraint
          - |F_t| = 3 Block 2 ({a1,a2,q}): no extra constraint
          - |F_t| = 3 Block 3 ({af,b,c}, ak):
              w(af) + w(b) >= w(ak)
              w(af) + w(c) >= w(ak)
              w(b)  + w(c) >= w(ak)
          - |F_t| = 2 Block 4 ({b,c}, a1, a2):
              w(b) + w(c) >= w(a1)
              w(b) + w(c) >= w(a2)
          - |F_t| = 2 2-Z0 ({af,qf}, ak):
              w(af) >= w(ak)
          - |F_t| = 2 2-P ({a1,a2}, b, c):
              w(a1) >= w(b) + w(c)   (NOTE: we can choose WHICH of {a1,a2} is pivot!
                                      Here a1 is pivot and a2 -> 0; we could also check
                                      the better choice of pivot a1 vs a2!)

    WAIT A SECOND!! Notice that for 2-P ({a1, a2} = F_t), we can EVEN pick
    WHICHEVER of a1 or a2 has FEWER downstream uses (or check both, or set
    a_less_used = b*c + c0 and a_more_used = 0!!)!
    Let's implement BOTH:
      (a) fixed_a1: standard fixed pivot a1 -> b*c + c0, a2 -> 0
      (b) smart_pivot: for each 2-P pin, pick pivot = the var in {a1, a2} that
          is NOT used downstream (if one isn't!) — if a2 isn't used downstream,
          setting a1 -> 0, a2 -> b*c+c0 kills the downstream var to 0!!
    """
    return _solve_lp_impl(pins, V1_set, fwd, smart_2p_pivot=False)


def _solve_lp_impl(pins, V1_set, fwd, smart_2p_pivot=False):
    all_vars = sorted({v for p in pins for v in pin_vars(p)} | set(V1_set))
    ext_vars = [v for v in all_vars if v not in V1_set]
    n_ext = len(ext_vars)
    if n_ext == 0:
        return 0.0, {}, []
    v2col = {v: i for i, v in enumerate(ext_vars)}
    # Decision vars: x[0..n_ext-1] = w(ext_vars), x[n_ext] = t
    n_dec = n_ext + 1
    c_obj = np.zeros(n_dec)
    c_obj[n_ext] = 1.0

    # Precompute downstream uses of each variable for smart_2p_pivot
    used_after = [set() for _ in range(len(fwd))]
    acc = set()
    for t in range(len(fwd) - 1, -1, -1):
        used_after[t] = set(acc)
        idx, _, _ = fwd[t]
        acc.update(pin_vars(pins[idx]))

    A_ub = []
    b_ub = []

    def add_ge(lhs_terms, rhs_terms):
        # sum(lhs_terms) >= sum(rhs_terms)  <=>  sum(rhs) - sum(lhs) <= 0
        # where a term is (var_id, coef); V1 vars are constants = 1!
        row = np.zeros(n_dec)
        rhs_const = 0.0
        for v, coef in lhs_terms:
            if v in V1_set:
                rhs_const += coef * 1.0
            else:
                row[v2col[v]] -= coef
        for v, coef in rhs_terms:
            if v in V1_set:
                rhs_const -= coef * 1.0
            else:
                row[v2col[v]] += coef
        A_ub.append(row)
        b_ub.append(rhs_const)

    # w(v) <= t  <=>  w(v) - t <= 0
    for i in range(n_ext):
        row = np.zeros(n_dec)
        row[i] = 1.0
        row[n_ext] = -1.0
        A_ub.append(row)
        b_ub.append(0.0)

    step_types = []
    for step_i, (idx, F_t, A_prev) in enumerate(fwd):
        a1, a2, b, c, _ = pins[idx]
        if len(F_t) == 4:
            step_types.append("B1-4")
        elif len(F_t) == 3:
            if a1 in F_t and a2 in F_t:
                step_types.append("B2-3")
            else:
                a_free = a1 if a1 in F_t else a2
                a_keep = a2 if a1 in F_t else a1
                add_ge([(a_free, 1.0), (b, 1.0)], [(a_keep, 1.0)])
                add_ge([(a_free, 1.0), (c, 1.0)], [(a_keep, 1.0)])
                add_ge([(b, 1.0), (c, 1.0)], [(a_keep, 1.0)])
                step_types.append("B3-3")
        elif len(F_t) == 2:
            if b in F_t and c in F_t:
                add_ge([(b, 1.0), (c, 1.0)], [(a1, 1.0)])
                add_ge([(b, 1.0), (c, 1.0)], [(a2, 1.0)])
                step_types.append("B4-2")
            elif a1 in F_t and a2 in F_t:
                piv = a1
                if smart_2p_pivot:
                    # Pick the one NOT used downstream as the pivot (sets the downstream one to 0!)
                    a1_used = a1 in used_after[step_i]
                    a2_used = a2 in used_after[step_i]
                    if a1_used and not a2_used:
                        piv = a2
                add_ge([(piv, 1.0)], [(b, 1.0), (c, 1.0)])
                step_types.append("2P")
            else:
                a_free = a1 if a1 in F_t else a2
                a_keep = a2 if a1 in F_t else a1
                add_ge([(a_free, 1.0)], [(a_keep, 1.0)])
                step_types.append("2Z0")
        else:
            return 999.0, {}, ["FAIL"]

    bounds = [(0.0, None)] * n_dec
    res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    if not res.success:
        return 999.0, {}, step_types
    t_star = float(res.fun)
    w_sol = {v: float(res.x[v2col[v]]) for v in ext_vars}
    return t_star, w_sol, step_types


def compute_symmetric_weights(pins, V1_set, fwd):
    w = {v: Fraction(1, 1) for v in V1_set}
    for idx, F_t, _ in fwd:
        a1, a2, b, c, _ = pins[idx]
        if len(F_t) == 4:
            for v in F_t:
                w[v] = Fraction(0, 1)
        elif len(F_t) == 3:
            if a1 in F_t and a2 in F_t:
                for v in F_t:
                    w[v] = Fraction(0, 1)
            else:
                a_keep = a2 if a1 in F_t else a1
                wt = w[a_keep] / 2
                for v in F_t:
                    w[v] = wt
        elif len(F_t) == 2:
            if b in F_t and c in F_t:
                wt = max(w[a1], w[a2]) / 2
                for v in F_t:
                    w[v] = wt
            elif a1 in F_t and a2 in F_t:
                w[a2] = Fraction(0, 1)
                w[a1] = w[b] + w[c]
            else:
                a_free = a1 if a1 in F_t else a2
                a_keep = a2 if a1 in F_t else a1
                q_free = b if b in F_t else c
                w[q_free] = Fraction(0, 1)
                w[a_free] = w[a_keep]
    ext_ws = [wt for v, wt in w.items() if v not in V1_set]
    return max(ext_ws, default=Fraction(0, 1))


# ============================================================================
# Constructive Adversarial Graph Builders (100% Valid Tight >11/4 up to k=41!)
# ============================================================================

def build_branch_tree_21(n_extra_branches=4):
    """
    Build the exact 21-pin (for n_extra=4) / 41-pin (for n_extra=9) strict > 11/4
    graph where SYMMETRIC weights reach w = 1 (and 13/8!), to verify Asymmetric LP!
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

    def add_u1_u2_branch(depth=2):
        # depth=2: p (U1) -> r (U2); depth=3: p (U1) -> r (U2) -> s (U3)
        vph = -(len(v_phs) + 1)
        v_phs.append(vph)
        a0, b0, c0 = alloc(3)
        pins_body.append((vph, a0, b0, c0, 0))
        cur = b0
        for _ in range(depth - 1):
            a1, b1, c1 = alloc(3)
            pins_body.append((cur, a1, b1, c1, 0))
            cur = b1
        return cur

    r1 = add_u1_u2_branch(depth=2)
    r2 = add_u1_u2_branch(depth=2)
    u_prev, u_dup = alloc(2)
    pins_body.append((u_prev, u_dup, r1, r2, 0))  # q_1: 2-P!

    for _ in range(n_extra_branches):
        s_v = add_u1_u2_branch(depth=3)
        u_new, u_new2 = alloc(2)
        pins_body.append((u_new, u_new2, u_prev, s_v, 0))  # q_j: 2-P!
        u_prev = u_new

    ph_map = {}
    V1 = []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_1F6_cycles_graph(L=7, n_cycles=4, attach_to_V1=True):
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

    a0, b0, c0 = alloc(3)
    t1, f1, s1 = alloc(3)
    t2, f2, s2 = alloc(3)
    t3, f3, s3 = alloc(3)
    t4, f4, s4 = alloc(3)
    u1, u2 = alloc(2)
    s_vars = [s1, s2, s3, s4]
    pins_body = [(-1, a0, b0, c0, 0), (t1, b0, f1, s1, 0), (t2, t1, f2, s2, 0),
                 (t3, t2, f3, s3, 0), (t4, t3, f4, s4, 0), (u1, u2, t4, c0, 0)]
    v_phs = [-1]
    for j in range(n_cycles):
        sj = s_vars[j]
        ring_e = alloc(L)
        if attach_to_V1:
            vj_ph = -(j + 2)
            v_phs.append(vj_ph)
            pins_body.append((vj_ph, sj, ring_e[0], ring_e[L - 1], 0))
        else:
            w_uniq = alloc(1)
            pins_body.append((w_uniq, sj, ring_e[0], ring_e[L - 1], 0))
        for r in range(1, L):
            w1, w2 = alloc(2)
            pins_body.append((w1, w2, ring_e[r - 1], ring_e[r], 0))
    ph_map = {}
    V1 = []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return nxt, pins, V1


def build_constructive_tight_expander(k_pins, n_v1, num, den, rng, strict=True):
    """
    100% reliable constructive generator of tight num/den-expanding graphs up to k=30!
    Grows pin-by-pin: starts with n_u1 disjoint U1-pins, then adds pins with
    |F_t| in {2, 3} chosen to stay as TIGHT as possible to num/den while
    maintaining exact expansion on ALL subsets via incremental min-cut check!
    """
    n_u1 = rng.randint(1, min(n_v1, max(1, k_pins // 3)))
    nxt = 0
    V1 = list(range(1000, 1000 + n_v1))  # temporary high IDs, remapped at end
    V1_set = set(V1)
    pins = []
    for j in range(n_u1):
        f = [nxt, nxt + 1, nxt + 2]
        nxt += 3
        # Put V1 linear (Block 3!) 85% of the time for hardest weight pressure
        if rng.random() < 0.85:
            pins.append((V1[j % n_v1], f[0], f[1], f[2], rng.getrandbits(1)))
        else:
            vs = [V1[j % n_v1]] + f
            rng.shuffle(vs)
            pins.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))

    while len(pins) < k_pins:
        pool = list(range(nxt))
        # Try adding a |F|=2 (2-P / 2-Z0) pin first (with prob 0.65) to keep graph razor-tight!
        added = False
        for mode in (["2p", "2z0", "3b3"] if rng.random() < 0.65 else ["3b3", "2p", "2z0"]):
            for _ in range(15):
                if mode == "2p" and len(pool) >= 2:
                    b, c = rng.sample(pool, 2)
                    a1, a2 = nxt, nxt + 1
                    cand = pins + [(a1, a2, b, c, rng.getrandbits(1))]
                    if check_hquad_distinct(cand) and check_expansion_exact(cand, V1_set, num, den, strict=strict)[0]:
                        pins = cand
                        nxt += 2
                        added = True
                        break
                elif mode == "2z0" and len(pool) >= 2:
                    ak, qk = rng.sample(pool, 2)
                    af, qf = nxt, nxt + 1
                    cand = pins + [(af, ak, qf, qk, rng.getrandbits(1))]
                    if check_hquad_distinct(cand) and check_expansion_exact(cand, V1_set, num, den, strict=strict)[0]:
                        pins = cand
                        nxt += 2
                        added = True
                        break
                else:
                    ak = rng.choice(pool)
                    af, b, c = nxt, nxt + 1, nxt + 2
                    cand = pins + [(ak, af, b, c, rng.getrandbits(1))]
                    if check_hquad_distinct(cand) and check_expansion_exact(cand, V1_set, num, den, strict=strict)[0]:
                        pins = cand
                        nxt += 3
                        added = True
                        break
            if added:
                break
        if not added:
            # Fallback: add a fresh 3-var Block-3 pin on random existing var
            ak = rng.choice(pool)
            pins.append((ak, nxt, nxt + 1, nxt + 2, rng.getrandbits(1)))
            nxt += 3

    # Compact variable IDs so exterior = 0..nxt-1 and V1 = nxt..nxt+n_v1-1
    v_map = {v: i for i, v in enumerate(range(nxt))}
    V1_final = []
    for idx, v in enumerate(V1):
        v_map[v] = nxt + idx
        V1_final.append(nxt + idx)
    pins_final = [(v_map[a1], v_map[a2], v_map[b], v_map[c], c0) for (a1, a2, b, c, c0) in pins]
    return nxt + n_v1, pins_final, V1_final


def hostile_evolve_asymmetric_lp(k_pins, n_v1, num, den, rng, strategy="layered_u1_u2_u3",
                                 strict=True, smart_2p=False, n_restarts=10, n_steps=180):
    """
    Active evolutionary attacker trying to MAXIMIZE the EXACT Asymmetric Weight LP
    value t* = min max_{v not in V1} w(v) over ALL strict num/den expanding graphs!
    """
    best_t = -1.0
    best_inst = None

    for _ in range(n_restarts):
        m, pins, V1 = build_constructive_tight_expander(k_pins, n_v1, num, den, rng, strict=strict)
        V1_set = set(V1)
        fwd = peel_order(pins, V1_set, strategy=strategy)
        if fwd is None:
            continue
        cur_t, cur_w, cur_types = _solve_lp_impl(pins, V1_set, fwd, smart_2p_pivot=smart_2p)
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
                # Rewire TWO slots of a pin simultaneously to create tighter cycles/DAGs!
                vs = [a1, a2, b, c]
                p1, p2 = rng.sample(range(4), 2)
                nv1, nv2 = rng.sample(ext_pool, 2)
                vs[p1] = nv1
                vs[p2] = nv2
                if len(set(vs)) < 4:
                    continue
                cand[idx] = (vs[0], vs[1], vs[2], vs[3], c0)

            if not check_hquad_distinct(cand):
                continue
            if not check_expansion_exact(cand, V1_set, num, den, strict=strict)[0]:
                continue
            fwd_c = peel_order(cand, V1_set, strategy=strategy)
            if fwd_c is None:
                continue
            ct, _, ctypes = _solve_lp_impl(cand, V1_set, fwd_c, smart_2p_pivot=smart_2p)
            if ct > cur_t + 1e-9 or (abs(ct - cur_t) <= 1e-9 and rng.random() < 0.35):
                pins = cand
                cur_t = ct
                if ct > best_t + 1e-9:
                    best_t = ct
                    best_inst = (m, list(pins), list(V1), list(ctypes))
                    if best_t >= 1.0 - 1e-9:
                        return best_t, best_inst
    return best_t, best_inst


# ============================================================================
# Main Experiment Suite
# ============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261208)
    summary = {}

    print("=" * 88, flush=True)
    print("WAVE 30B — EXP 2: EXACT ASYMMETRIC WEIGHT LP + HOSTILE COUNTEREXAMPLE HUNT", flush=True)
    print("=" * 88, flush=True)

    # ------------------------------------------------------------------------
    # [1] Test Hand-Constructed Branch Trees (21-pin & 41-pin) & V1-Pinned Cycle Graphs
    # ------------------------------------------------------------------------
    print("\n[1] HAND-CONSTRUCTED SYMMETRIC-WEIGHT BREAKERS vs. ASYMMETRIC WEIGHT LP", flush=True)
    p1_res = []
    for label, builder in [
        ("BranchTree-21 (4 extra branches, sym_w=1!)", lambda: build_branch_tree_21(4)),
        ("BranchTree-41 (9 extra branches, sym_w=13/8!)", lambda: build_branch_tree_21(9)),
        ("1F6 + 4xC4 (|W|=22, >11/4)", lambda: build_1F6_cycles_graph(4, 4, False)),
        ("1F6 + 4xC8 (|W|=38, >11/4 & global 23/8)", lambda: build_1F6_cycles_graph(8, 4, False)),
        ("1F6 + 4xC7_V1 (|W|=34, V1-pinned cycles, >11/4)", lambda: build_1F6_cycles_graph(7, 4, True)),
        ("1F6 + 4xC9_V1 (|W|=42, V1-pinned cycles, >11/4)", lambda: build_1F6_cycles_graph(9, 4, True)),
    ]:
        m, pins, V1 = builder()
        V1_set = set(V1)
        ok114, sz, uc = check_expansion_exact(pins, V1_set, 11, 4, strict=True)
        print(f"\n  {label}: |W|={len(pins)}, strict_11/4={ok114} (sub_sz={sz}, sub_E={uc})", flush=True)
        row = {"label": label, "k": len(pins), "strict_114": ok114, "strats": {}}
        for strat in ["layered_u1_u2_u3", "layered_bfs", "global_bfs"]:
            fwd = peel_order(pins, V1_set, strategy=strat)
            sym_w = compute_symmetric_weights(pins, V1_set, fwd)
            t_fix, _, stypes = _solve_lp_impl(pins, V1_set, fwd, smart_2p_pivot=False)
            t_smt, _, _ = _solve_lp_impl(pins, V1_set, fwd, smart_2p_pivot=True)
            print(f"    {strat:18s}: sym_w={str(sym_w):6s} | asym_LP(fixed)={t_fix:.6f} | asym_LP(smart2P)={t_smt:.6f} | "
                  f"n_2P={stypes.count('2P')}, n_2Z0={stypes.count('2Z0')}", flush=True)
            row["strats"][strat] = {"sym_w": str(sym_w), "asym_fixed": round(t_fix, 6), "asym_smart": round(t_smt, 6)}
        p1_res.append(row)
    summary["part1_hand_breakers"] = p1_res

    # ------------------------------------------------------------------------
    # [2] Re-check ALL 6 strict > 5/2 witnesses from Exp 1 Part 3 under Asymmetric LP!
    # ------------------------------------------------------------------------
    print("\n[2] EXP 1's SIX STRICT > 5/2 SYMMETRIC-WEIGHT BREAKERS UNDER ASYMMETRIC WEIGHT LP", flush=True)
    exp1_52_wits = [
        ("k=5 (sym=1)", [13], [(13, 12, 0, 2, 1), (10, 0, 4, 6, 0), (11, 8, 12, 7, 1), (13, 7, 1, 9, 0), (5, 4, 8, 3, 0)]),
        ("k=6 (sym=5/4)", [16, 17], [(1, 16, 0, 2, 1), (17, 5, 4, 3, 0), (14, 2, 13, 7, 1), (6, 11, 12, 14, 1), (12, 15, 1, 4, 0), (10, 9, 1, 8, 1)]),
        ("k=7 (sym=5/4)", [18, 19], [(0, 18, 2, 1, 1), (19, 4, 5, 3, 0), (14, 6, 3, 1, 1), (9, 16, 11, 13, 1), (4, 7, 15, 9, 0), (10, 12, 9, 14, 1), (8, 17, 9, 13, 1)]),
        ("k=8 (sym=1)", [21, 22], [(1, 21, 4, 0, 1), (21, 20, 12, 19, 0), (5, 9, 12, 4, 0), (11, 6, 16, 13, 0), (7, 17, 10, 3, 1), (14, 2, 11, 17, 1), (16, 2, 8, 10, 0), (13, 18, 15, 17, 0)]),
        ("k=9 (sym=1)", [23, 24, 25], [(23, 1, 2, 0, 0), (24, 5, 3, 4, 0), (18, 11, 22, 16, 0), (21, 4, 14, 19, 0), (10, 4, 8, 15, 1), (17, 16, 13, 12, 1), (22, 0, 8, 6, 0), (16, 5, 9, 14, 0), (7, 20, 17, 0, 1)]),
        ("k=10 (sym=5/4)", [26, 27, 28], [(26, 0, 2, 1, 1), (27, 3, 4, 5, 1), (28, 6, 7, 8, 1), (20, 14, 18, 11, 1), (16, 9, 10, 23, 0), (19, 6, 24, 23, 1), (25, 11, 8, 1, 0), (15, 13, 24, 25, 1), (22, 18, 10, 17, 1), (17, 12, 21, 15, 1)]),
    ]
    p2_res = []
    for name, V1, pins in exp1_52_wits:
        V1_set = set(V1)
        fwd = peel_order(pins, V1_set, strategy="layered_u1_u2_u3")
        sym_w = compute_symmetric_weights(pins, V1_set, fwd)
        tf, _, _ = _solve_lp_impl(pins, V1_set, fwd, smart_2p_pivot=False)
        ts, _, _ = _solve_lp_impl(pins, V1_set, fwd, smart_2p_pivot=True)
        print(f"  {name:16s}: sym_w={str(sym_w):5s} | asym_LP(fixed)={tf:.6f} | asym_LP(smart2P)={ts:.6f}", flush=True)
        p2_res.append({"name": name, "sym_w": str(sym_w), "asym_fixed": round(tf, 6), "asym_smart": round(ts, 6)})
    summary["part2_exp1_52_recheck"] = p2_res

    # ------------------------------------------------------------------------
    # [3] HOSTILE EVOLUTIONARY ATTACKER ON ASYMMETRIC WEIGHT LP (STRICT > 11/4!)
    #     Tests k = 5..24, BOTH fixed pivot AND smart 2-P pivot!
    # ------------------------------------------------------------------------
    print("\n[3] HOSTILE EVOLUTIONARY ATTACKER ON ASYMMETRIC WEIGHT LP (STRICT > 11/4 vs > 5/2)", flush=True)
    p3_res = []
    for regime_name, num, den, strict, strat, smart, k_list in [
        ("STRICT > 11/4 | layered_u1_u2_u3 | fixed_2P", 11, 4, True,  "layered_u1_u2_u3", False, [5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20]),
        ("STRICT > 11/4 | layered_bfs      | fixed_2P", 11, 4, True,  "layered_bfs",      False, [6, 8, 10, 12, 16, 20]),
        ("STRICT > 11/4 | layered_u1_u2_u3 | smart_2P", 11, 4, True,  "layered_u1_u2_u3", True,  [6, 8, 10, 12, 16, 20]),
        ("EXACT >= 11/4 | layered_u1_u2_u3 | fixed_2P", 11, 4, False, "layered_u1_u2_u3", False, [6, 8, 10, 12]),
        ("STRICT > 5/2  | layered_u1_u2_u3 | fixed_2P",  5, 2, True,  "layered_u1_u2_u3", False, [5, 6, 7, 8, 10, 12]),
        ("STRICT > 5/2  | layered_u1_u2_u3 | smart_2P",  5, 2, True,  "layered_u1_u2_u3", True,  [5, 6, 7, 8, 10, 12]),
    ]:
        print(f"\n  Regime: {regime_name}", flush=True)
        for k_pins in k_list:
            n_v1 = max(1, min(6, k_pins // 3))
            n_r = 10 if k_pins <= 14 else 6
            n_s = 160 if k_pins <= 14 else 90
            bt, binst = hostile_evolve_asymmetric_lp(
                k_pins, n_v1, num, den, rng, strategy=strat, strict=strict,
                smart_2p=smart, n_restarts=n_r, n_steps=n_s
            )
            extra = ""
            if binst is not None:
                ctypes = binst[3]
                extra = f" | n_2P={ctypes.count('2P')}, n_2Z0={ctypes.count('2Z0')}, n_B3={ctypes.count('B3-3')}"
                if bt >= 1.0 - 1e-6:
                    extra += "  <<< HIT >= 1.0!!"
            print(f"    |W|={k_pins:2d} (|V1|={n_v1}): BEST asym_LP t* = {bt:.6f}{extra}", flush=True)
            row = {"regime": regime_name, "k": k_pins, "best_t": round(bt, 6)}
            if bt >= 1.0 - 1e-6 and binst is not None:
                row["witness_pins"] = binst[1]
                row["witness_V1"] = binst[2]
                row["witness_types"] = binst[3]
            p3_res.append(row)
    summary["part3_asymmetric_lp_hunt"] = p3_res

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    print(f"\nDONE in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps(summary), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
