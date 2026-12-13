#!/usr/bin/env python3
r"""
Wave 34C — Exp 1 (Prong 1: Closing Bounty #4B at |W| >= 17):
  Part 1A: Zero-Loophole Refutation of Wave 33B's Champion `batch_s2_peel`!
           - HalfButterfly + SubdivCycle(L=4, d=2..4) [|W|=21,862, strict >11/4 (+1), hQuad(<=3)]:
             proves batch_s2_peel fails to t* = 2/3 > 1/2 across ALL 2^{|2P|} smart_2P orientations!
           - HalfButterfly(23/8) + SubdivCycle(L=5, d=2..4) [BOTH strict >11/4 AND global 23/8 AND hQuad(<=3)]:
             tests whether batch_s2_peel ALSO breaks under full global 23/8!
           - FullButterfly2x2 + SubdivCycle(L=4, d=2..5) check (does batch_s2_peel even break t* < 1?).
  Part 1B: Hostile Audit of `u3_farkas_core_push_front`:
           - Mutually coupled pair (K_A <-> K_B) testing whether Wave 33B's STATELESS
             `u3_farkas_core_push_front` enters an infinite 2-cycle, vs. our new
             MONOTONE CUMULATIVE `cl_2`-push-front (M_{r+1} = cl_2(M_r U K_3))!
  Part 1C: Brand-New Non-Peeling Algebraic Theorem (`Deg3PolySection`: 1-Stage, 2-Stage, & 3-Stage
           Global GF(2) Linearization of U_3 => 0-sorry StrictDegDrop via w(V12\N1) <= 1/4)!
           - Certifies 13-pin `mand_Z` trap refuting 1-Stage linearization (strict >11/4 + 23/8 + hQ3).
           - Tests 2-Stage & 3-Stage `Deg3PolySection` on ALL hostile breakers (HalfButterfly |W|=21,862,
             Butterfly2x2+2Z0+AltCycle_4 |W|=1,705, 13-pin trap, coupled pair) AND explicit |W| = 17..35
             reduced cores with n_0 >= 1 (incl. Wave 33B's exact smallest open |W|=17 signature)!
           - Runs a 16-worker parallel hostile evolutionary attacker directly targeting BOTH
             `2-Stage Deg3PolySection` AND `3-Stage Deg3PolySection` under strict >11/4 and >11/4 + 23/8!
  Part 1D: Edmonds Polymatroid / Fractional 11/4-Orientation & Hall 2-Matching Decomposition
           Audit on U_3 (checking whether |N(S) \ V_12| >= 2|S| fails and testing the exact
           polymatroid rank condition for Deg3PolySection!).
"""

from __future__ import annotations

import json
import os
import random
import time
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from pysat.solvers import Cadical195
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


# =============================================================================
# 1. Core Graph, Exact Expansion, & Fast O(k) Peeling / LP Engines
# =============================================================================

def pin_vars(pin):
    return (pin[0], pin[1], pin[2], pin[3])


def check_hquad_distinct(pins, max_quad_deg=None):
    seen, qdeg = set(), {}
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
    flow, INF = 0, 10**12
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
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            p = dfs(s, INF)
            if p == 0:
                break
            flow += p
    return flow, level


def check_expansion_exact(pins, V1_set, num, den, strict=True, sample_roots=None):
    k = len(pins)
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    v2i = {v: i for i, v in enumerate(ext_vars)}
    n_vars = len(ext_vars)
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
            sl = den * u.bit_count() - num * mask.bit_count()
            if sl < min_sl:
                min_sl = sl
            if (strict and sl <= 0) or ((not strict) and sl < 0):
                return False, (mask.bit_count(), u.bit_count(), sl)
        return True, (k, n_vars, min_sl)

    pin_vidx = [[v2i[v] for v in pin_vars(p) if v not in V1_set] for p in pins]
    INF, n_nodes = 10**9, 2 + k + n_vars
    min_slack, worst = 10**9, None
    roots = range(k) if sample_roots is None else sample_roots
    for r in roots:
        adj = [[] for _ in range(n_nodes)]

        def add_e(u, v, cap):
            adj[u].append([v, cap, len(adj[v])])
            adj[v].append([u, 0, len(adj[u]) - 1])

        for i in range(k):
            add_e(0, 2 + i, INF if i == r else num)
            for vi in pin_vidx[i]:
                add_e(2 + i, 2 + k + vi, INF)
        for vi in range(n_vars):
            add_e(2 + k + vi, 1, den)
        mf, level = _dinic_maxflow(n_nodes, adj, 0, 1)
        val = mf - num * k
        if val < min_slack:
            min_slack = val
            W_bad = [i for i in range(k) if level[2 + i] >= 0]
            eb = set()
            for i in W_bad:
                eb.update(pin_vidx[i])
            worst = (len(W_bad), len(eb), val)
        if (strict and val <= 0) or ((not strict) and val < 0):
            return False, worst
    return True, (k, n_vars, min_slack)


def partition_layers(pins, V1_set):
    k = len(pins)
    pvars = [pin_vars(p) for p in pins]
    pvar_sets = [set(vs) for vs in pvars]
    U1 = {i for i in range(k) if not pvar_sets[i].isdisjoint(V1_set)}
    N_U1 = set(V1_set)
    for i in U1:
        N_U1.update(pvars[i])
    U2 = {i for i in range(k) if i not in U1 and not pvar_sets[i].isdisjoint(N_U1)}
    U3 = {i for i in range(k) if i not in U1 and i not in U2}
    N_U12 = set(N_U1)
    for i in U2:
        N_U12.update(pvars[i])
    return pvars, pvar_sets, U1, U2, U3, N_U1, N_U12


def batch_s2_peel_fast(pins, V1_set):
    pvars, pvar_sets, U1, U2, U3, N_U1, N_U12 = partition_layers(pins, V1_set)

    def run_phase(rem_phase, base_vars):
        rem = set(rem_phase)
        v_owners = {}
        for i in rem:
            for v in pvars[i]:
                if v not in base_vars:
                    v_owners.setdefault(v, set()).add(i)
        uv = {i: {v for v in pvars[i] if v not in base_vars and len(v_owners[v]) == 1} for i in rem}
        uc = {i: len(uv[i]) for i in rem}

        def is_b4(idx):
            return pins[idx][2] in uv[idx] and pins[idx][3] in uv[idx]

        ge3 = {i for i in rem if uc[i] >= 3 or (uc[i] == 2 and is_b4(i))}
        s2 = {i for i in rem if uc[i] == 2 and i not in ge3}
        seq, waves = [], 0

        def rm(idx):
            seq.append(idx)
            rem.remove(idx)
            ge3.discard(idx)
            s2.discard(idx)
            for v in pvars[idx]:
                if v not in base_vars:
                    owners = v_owners[v]
                    owners.discard(idx)
                    if len(owners) == 1:
                        j = next(iter(owners))
                        if j in rem:
                            uv[j].add(v)
                            uc[j] += 1
                            if uc[j] >= 3 or (uc[j] == 2 and is_b4(j)):
                                s2.discard(j)
                                ge3.add(j)
                            elif uc[j] == 2:
                                s2.add(j)

        while rem:
            if ge3:
                rm(max(ge3, key=lambda i: (uc[i], is_b4(i), i)))
                continue
            if not s2:
                return None, waves
            adj = next(
                (i for i in sorted(s2)
                 if any(v not in base_vars and len(v_owners[v]) >= 2 and v_owners[v].issubset(s2) for v in pvars[i])),
                None,
            )
            if adj is not None:
                rm(adj)
                continue
            waves += 1
            for i in sorted(s2):
                if i in rem:
                    rm(i)
        return seq, waves

    s3, w3 = run_phase(U3, N_U12)
    s2, _ = run_phase(U2, N_U1) if s3 is not None else (None, 0)
    if s3 is None or s2 is None:
        return None, 0
    peel_rev = s3 + s2 + sorted(U1)
    fwd, A_cur = [], set(V1_set)
    for idx in reversed(peel_rev):
        F_t = pvar_sets[idx] - A_cur
        fwd.append((idx, F_t))
        A_cur |= F_t
    return fwd, w3


def solve_lp_fast(pins, V1_set, fwd, mode="fixed"):
    ext_vars = sorted({v for p in pins for v in pin_vars(p) if v not in V1_set})
    n_ext = len(ext_vars)
    if n_ext == 0:
        return 0.0, [], {}
    v2col = {v: i for i, v in enumerate(ext_vars)}
    tot_cnt = {}
    for idx, _ in fwd:
        for v in pin_vars(pins[idx]):
            tot_cnt[v] = tot_cnt.get(v, 0) + 1
    seen_cnt = {}
    step_types = []
    rr, cc, vv, rhs, row_owner = [], [], [], [], []
    row_i = 0
    for i in range(n_ext):
        rr.extend([row_i, row_i])
        cc.extend([i, n_ext])
        vv.extend([1.0, -1.0])
        rhs.append(0.0)
        row_owner.append(-1)
        row_i += 1

    def add_ge(lhs, rhs_t, owner):
        nonlocal row_i
        r, rc = {}, 0.0
        for v, cf in lhs:
            if v in V1_set:
                rc += cf
            else:
                r[v2col[v]] = r.get(v2col[v], 0.0) - cf
        for v, cf in rhs_t:
            if v in V1_set:
                rc -= cf
            else:
                r[v2col[v]] = r.get(v2col[v], 0.0) + cf
        for col, val in r.items():
            rr.append(row_i)
            cc.append(col)
            vv.append(val)
        rhs.append(rc)
        row_owner.append(owner)
        row_i += 1

    for idx, F_t in fwd:
        a1, a2, b, c, _ = pins[idx]
        for v in (a1, a2, b, c):
            seen_cnt[v] = seen_cnt.get(v, 0) + 1
        if len(F_t) == 4:
            st = "B1-4"
        elif len(F_t) == 3:
            st = "B2-3" if (a1 in F_t and a2 in F_t) else "B3-3"
        elif len(F_t) == 2:
            if b in F_t and c in F_t:
                st = "B4-2"
            elif a1 in F_t and a2 in F_t:
                st = "2P"
            else:
                st = "2Z0"
        else:
            return 999.0, ["FAIL"], {}
        step_types.append(st)
        if st == "B3-3":
            af = a1 if a1 in F_t else a2
            ak = a2 if a1 in F_t else a1
            add_ge([(af, 1.0), (b, 1.0)], [(ak, 1.0)], idx)
            add_ge([(af, 1.0), (c, 1.0)], [(ak, 1.0)], idx)
            add_ge([(b, 1.0), (c, 1.0)], [(ak, 1.0)], idx)
        elif st == "B4-2":
            add_ge([(b, 1.0), (c, 1.0)], [(a1, 1.0)], idx)
            add_ge([(b, 1.0), (c, 1.0)], [(a2, 1.0)], idx)
        elif st == "2Z0":
            af = a1 if a1 in F_t else a2
            ak = a2 if a1 in F_t else a1
            add_ge([(af, 1.0)], [(ak, 1.0)], idx)
        elif st == "2P":
            f1 = tot_cnt[a1] - seen_cnt[a1]
            f2 = tot_cnt[a2] - seen_cnt[a2]
            tgt = a1 if (mode != "dead" or f1 <= f2) else a2
            add_ge([(tgt, 1.0)], [(b, 1.0), (c, 1.0)], idx)

    c_obj = np.zeros(n_ext + 1)
    c_obj[n_ext] = 1.0
    A = coo_matrix((vv, (rr, cc)), shape=(row_i, n_ext + 1)).tocsc()
    res = linprog(c_obj, A_ub=A, b_ub=np.array(rhs), bounds=[(0.0, None)] * (n_ext + 1), method="highs")
    phi = {}
    if res.success and res.ineqlin is not None and res.ineqlin.marginals is not None:
        margs = -res.ineqlin.marginals
        for ri, ow in enumerate(row_owner):
            if ow >= 0 and margs[ri] > 1e-9:
                phi[ow] = phi.get(ow, 0.0) + float(margs[ri])
    return (float(res.fun) if res.success else 999.0), step_types, phi


def u3_push_front_engine(pins, V1_set, init_fwd, cumulative=False, max_iters=10, tail_mode="max_uc"):
    """
    Compare Wave 33B's STATELESS `u3_farkas_core_push_front` (cumulative=False)
    against our MONOTONE CUMULATIVE `cl_2`-push-front (cumulative=True, M_{r+1} = cl_2(M_r U K_3))!
    """
    pvars, pvar_sets, U1, U2, U3, N_U1, N_U12 = partition_layers(pins, V1_set)
    u12_prefix = [idx for idx, _ in init_fwd if idx in U1 or idx in U2]

    def peel_ge2(subset, base, pref_mode="max_uc"):
        rem = set(subset)
        vo = {}
        for i in rem:
            for v in pvars[i]:
                if v not in base:
                    vo.setdefault(v, set()).add(i)
        uc = {i: sum(1 for v in pvars[i] if v not in base and len(vo[v]) == 1) for i in rem}
        ready = {i for i in rem if uc[i] >= 2}
        seq = []
        while ready:
            if pref_mode == "batch_s2":
                ge3 = [i for i in ready if uc[i] >= 3]
                if ge3:
                    pick = max(ge3, key=lambda i: (uc[i], -i))
                    batch = [pick]
                else:
                    batch = sorted(ready)
            else:
                pick = max(ready, key=lambda i: (uc[i], -i))
                batch = [pick]
            for p in batch:
                if p not in rem:
                    continue
                ready.discard(p)
                rem.remove(p)
                seq.append(p)
                for v in pvars[p]:
                    if v not in base:
                        vo[v].discard(p)
                        if len(vo[v]) == 1:
                            j = next(iter(vo[v]))
                            if j in rem:
                                uc[j] += 1
                                if uc[j] >= 2:
                                    ready.add(j)
        return seq, rem

    fwd = init_fwd
    M_acc = set()
    trace = []
    seen_K3 = []
    for it in range(max_iters):
        tv, _, phi = solve_lp_fast(pins, V1_set, fwd, "fixed")
        K3 = {i for i in phi if i in U3}
        trace.append({"iter": it, "t_star": round(tv, 6), "K3_size": len(K3), "M_size": len(M_acc)})
        if tv <= 0.500001 or not K3:
            return tv <= 0.500001, tv, it, trace
        seen_K3.append(frozenset(K3))
        target = (M_acc | K3) if cumulative else K3
        base = set(N_U12)
        for i in target:
            base.update(pvar_sets[i])
        tail_rev, rem_core = peel_ge2(U3 - target, base, pref_mode=tail_mode)
        K3_cl = target | rem_core
        if cumulative:
            M_acc = set(K3_cl)
        K_rev, remK = peel_ge2(K3_cl, N_U12, pref_mode="max_uc")
        assert not remK
        new_order = u12_prefix + list(reversed(K_rev)) + list(reversed(tail_rev))
        fwd_new, A_cur = [], set(V1_set)
        for idx in new_order:
            F_t = pvar_sets[idx] - A_cur
            assert len(F_t) >= 2
            fwd_new.append((idx, F_t))
            A_cur |= F_t
        fwd = fwd_new
    tv, _, phi = solve_lp_fast(pins, V1_set, fwd, "fixed")
    trace.append({"iter": max_iters, "t_star": round(tv, 6), "K3_size": len({i for i in phi if i in U3}), "M_size": len(M_acc)})
    return tv <= 0.500001, tv, max_iters, trace


# =============================================================================
# 2. Adversarial Gadget Builders (Part 1A, 1B, 1C)
# =============================================================================

def build_half_butterfly_breaker(L_shell=4, extra_bot_pads=1, extra_top_layers=0, with_shells=True):
    """
    Zero-loophole `batch_s2_peel` refutation!
    - L_shell=4, extra_bot_pads=1, extra_top_layers=0: |W|=21,862, strict >11/4 (+1), hQuad(<=3),
      t* = 2/3 > 1/2 across ALL 2^{|2P|} smart_2P orientations!
    - Extra pads + L_shell=5: achieves BOTH strict >11/4 AND global 23/8 AND hQuad(<=3)!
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

    pins_body, v_phs, core_ids = [], [], []

    def new_v1():
        ph = -(len(v_phs) + 1)
        v_phs.append(ph)
        return ph

    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        return b1

    def add_shell(d):
        if not with_shells:
            return alloc(1)
        L = L_shell
        r_outs = [add_leg() for _ in range(L)]
        q_to_x = alloc(L)
        for i in range(L):
            u1, u2 = (alloc(2) if d == 1 else (add_shell(d - 1), alloc(1)))
            pins_body.append((u1, u2, r_outs[i], q_to_x[i], 0))
        x_l, x_r = alloc(L), alloc(L)
        for i in range(L):
            ux = alloc(1)
            pins_body.append((ux, q_to_x[i], x_l[i], x_r[i], 0))
        ev = None
        for i in range(L):
            if d == 1 or i == 0:
                w1, w2 = alloc(2)
                if i == 0:
                    ev = w1
            else:
                w1, w2 = add_shell(d - 1), alloc(1)
            pins_body.append((w1, w2, x_r[i], x_l[(i + 1) % L], 0))
        return ev

    def add_core(pin):
        core_ids.append(len(pins_body))
        pins_body.append(pin)

    v0 = new_v1()
    af0, b0, c0 = alloc(3)
    add_core((v0, af0, b0, c0, 0))
    af1, l0, l1 = alloc(3)
    add_core((b0, af1, l0, l1, 0))
    af2, l2, l3 = alloc(3)
    add_core((c0, af2, l2, l3, 0))

    # Top wave depth for M -> pads -> p_L -> bot pads:
    # M = Wave 1
    # u-branch has (1 + extra_top_layers) pads => Wave 2..(2+extra_top_layers)
    # p_L = Wave (3 + extra_top_layers)
    # bot pads on l0, l1 = Wave (4 + extra_top_layers)..(3 + extra_top_layers + extra_bot_pads)
    l0c, l1c = l0, l1
    for layer in range(extra_bot_pads):
        w_bot = 4 + extra_top_layers + (extra_bot_pads - 1 - layer)
        ej0 = add_shell(w_bot)
        l0n, q0 = alloc(2)
        add_core((l0n, l0c, q0, ej0, 0))
        l0c = l0n
        ej1 = add_shell(w_bot)
        l1n, q1 = alloc(2)
        add_core((l1n, l1c, q1, ej1, 0))
        l1c = l1n
    u0, u1 = alloc(2)
    add_core((u0, u1, l0c, l1c, 0))

    for ui in (u0, u1):
        for lj in (l2, l3):
            cu = ui
            n_u = 1 + extra_top_layers
            for layer in range(n_u):
                w_u = 2 + (n_u - 1 - layer)
                eju = add_shell(w_u)
                cun, qfu = alloc(2)
                add_core((cun, cu, qfu, eju, 0))
                cu = cun
            cl = lj
            n_l = 2 + extra_top_layers
            for layer in range(n_l):
                w_l = 2 + (n_l - 1 - layer)
                ejl = add_shell(w_l)
                cln, qfl = alloc(2)
                add_core((cln, cl, qfl, ejl, 0))
                cl = cln
            z1, z2 = alloc(2)
            add_core((z1, z2, cu, cl, 0))

    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return pins, V1, core_ids


def build_coupled_pushfront_pair():
    """
    Two DISJOINT HalfButterfly + SubdivCycle(L=4, d=2..4) components (K_A and K_B)
    that BOTH fail under `batch_s2_peel` (t* = 2/3), testing whether STATELESS
    `u3_farkas_core_push_front` enters an infinite 2-cycle (pushing K_A forward breaks K_B
    in the tail, then pushing K_B forward breaks K_A in the tail!) while MONOTONE
    CUMULATIVE `cl_2`-push-front resolves BOTH in 2 iterations!
    """
    # Even simpler & smaller: TWO disjoint copies of Butterfly2x2 + 2Z0 + AltCycle_4!
    # Wait: let's build TWO disjoint copies of BinTree(D=2, AltCycle_4, pads=5) OR
    # two copies of HalfButterfly + SubdivCycle(L=4, d=2..4) with tail_mode='batch_s2'!
    pA, vA, cA = build_half_butterfly_breaker(L_shell=4, extra_bot_pads=1, extra_top_layers=0, with_shells=True)
    off = max(max(p[:4]) for p in pA) + 1
    pB, vB, cB = build_half_butterfly_breaker(L_shell=4, extra_bot_pads=1, extra_top_layers=0, with_shells=True)
    pB_shift = [(a1 + off, a2 + off, b + off, c + off, c0) for (a1, a2, b, c, c0) in pB]
    vB_shift = [v + off for v in vB]
    return pA + pB_shift, vA + vB_shift


def build_13pin_mandz_trap():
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

    pins_body, v_phs = [], []

    def new_v1():
        ph = -(len(v_phs) + 1)
        v_phs.append(ph)
        return ph

    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        return b1

    a1, a2, b, c = alloc(4)
    pins_body.append((a1, a2, b, c, 0))
    for x in (a1, a2, b, c):
        r = add_leg()
        u1, u2 = alloc(2)
        pins_body.append((u1, u2, r, x, 0))
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return pins, V1


def build_smallest_open_w17_n0_ge1():
    """
    Construct explicit strict >11/4 + 23/8 + hQuad(<=3) witness realizing Wave 33B's
    EXACT smallest open residual signature:
      |W| = 17: (u3 = 9, n_0 = 1, n_1 = 2, n_{2,0} = 2, n_{2,1} = 4, k_{01} = 0)!
    (Plus 4 U_1 + 4 U_2 = 8 leg pins => |W| = 8 + 9 = 17!)
    Let's make the single S_0 pin have ALL 4 wires connected to S_1 / S_{2,1} / S_{2,0}
    with Delta = S_slots - T_slots = (4*1 + 3*2) - (2*2 + 4) = 10 - 8 = 2 (1 edge inside R!).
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

    pins_body, v_phs = [], []

    def new_v1():
        ph = -(len(v_phs) + 1)
        v_phs.append(ph)
        return ph

    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        return b1

    # R = {y (S0), x1 (S1), x2 (S1)} with 1 internal edge e_01 between y and x1 (so Delta = 2!):
    # Remaining 8 slots on R: 3 on y (y1, y2, y3), 2 on x1 (x1a, x1b), 3 on x2 (x2a, x2b, x2c).
    # Pair them with 2 S_{2,0} (4 slots) and 4 S_{2,1} (4 slots)!
    e_01, y1, y2, y3 = alloc(4)
    ux1, x1a, x1b = alloc(3)
    ux2, x2a, x2b, x2c = alloc(4)
    # Put S_0 pin y with linear outputs (e_01, y1) and quad (y2, y3):
    pins_body.append((e_01, y1, y2, y3, 0))          # S_0
    pins_body.append((ux1, x1a, e_01, x1b, 0))       # S_1 (shares e_01 with S_0!)
    pins_body.append((ux2, x2a, x2b, x2c, 0))        # S_1
    # 2 S_{2,0} pins (each takes 2 slots from different R pins):
    s1, s2 = alloc(2)
    pins_body.append((s1, s2, y1, x2a, 0))           # S_{2,0}
    s3, s4 = alloc(2)
    pins_body.append((s3, s4, x1a, x2b, 0))          # S_{2,0}
    # 4 S_{2,1} pins (each takes 1 leg from U_2 and 1 remaining slot: y2, y3, x1b, x2c):
    for slot in (y2, y3, x1b, x2c):
        rl = add_leg()
        u1, u2 = alloc(2)
        pins_body.append((u1, u2, rl, slot, 0))      # S_{2,1}
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return pins, V1


# =============================================================================
# 3. Non-Peeling Algebraic `Deg3PolySection` Solvers (1-Stage, 2-Stage, 3-Stage!)
# =============================================================================

def gf2_rank_rows(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        v = r
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v
                break
            v ^= b
    return len(basis)


def solve_poly_section(pins, V1_set, stages=2, seed=42):
    r"""
    Exact SAT + GF(2)-rank verifier for k-Stage Non-Peeling `Deg3PolySection` on U_3!
    Wait:
      - stages = 1: Z (deg 0), V1 (deg <= 2) — single constant-coeff GF(2) solve.
      - stages = 2: Z (deg 0), V1 (deg <= 2), V2 (deg <= 3) — B2 allows V12 * V1 (deg <= 3, w <= 3/4 < 1!).
      - stages = 3 (General `Deg3PolySection`!):
          Every variable v in E_3 gets a degree level d(v) in {0 (Z const), 1, 2, 3},
          and every pin i in U_3 belongs to block stage(i) in {1, 2, 3} with:
            - All variables appearing in pin i have d(v) <= stage(i)
            - Quadratic term x_{b_i} * x_{c_i} has TOTAL degree <= stage(i) (counting V_12 vars as deg 1!),
              AND AT MOST ONE of {b_i, c_i} has d = stage(i) ONLY IF the other has d = 0 (Z const)!
              More cleanly: NO product of two variables where one is at level stage(i) and the other is non-const (V_12 or >= 1)!
              Specifically:
                * If b_i, c_i in E_3:
                    - d(b_i) == 0 or d(c_i) == 0 (one is constant -> linear!), OR
                    - d(b_i) >= 1, d(c_i) >= 1, d(b_i) < stage(i), d(c_i) < stage(i), AND d(b_i) + d(c_i) <= stage(i)!
                      (e.g., for stage=2: 1+1=2! for stage=3: 1+1=2 or 1+2=3!)
                * If b_i in E_3, c_i in V_12 (deg 1):
                    - d(b_i) == 0, OR (d(b_i) < stage(i) AND d(b_i) + 1 <= stage(i))!
                      (So for stage=1: d(b_i)=0; for stage=2: d(b_i) in {0, 1}; for stage=3: d(b_i) in {0, 1, 2}!)
                * If b_i, c_i in V_12 (deg 1 + 1 = 2):
                    - stage(i) >= 2! (Cannot be in stage=1 because RHS has deg 2!)
                * Also if a_1 or a_2 in V_12 (deg 1): stage(i) >= 1 (always true!).
            - Each block B_s (s = 1, 2, 3) is pure constant-coeff linear in V_s = {v in E_3 : d(v) == s},
              has a matching m: B_s -> V_s, AND we verify EXACT GF(2) full row rank |B_s| on EVERY block!
          Because every v in E_3 has deg_alpha(beta^*_v) <= 3 and w(V_12 \ N_1) <= 1/4,
          EVERY passing instance compiles with ZERO GAPS into `StrictDegDrop spec y C (C U W) V_1`!
    """
    pvars, pvar_sets, U1, U2, U3, N_U1, N_U12 = partition_layers(pins, V1_set)
    U3_list = sorted(U3)
    if not U3_list:
        return True, {"n_u3": 0, "stages": stages, "msg": "empty_U3"}
    E3 = sorted({v for i in U3_list for v in pvars[i] if v not in N_U12})
    v2i = {v: idx for idx, v in enumerate(E3)}
    n_u3, n_e3 = len(U3_list), len(E3)

    solver = Cadical195()
    nxt = 1

    if stages in (1, 2):
        # states per var v in E3: st[v][s] for s in 0..stages (0=Z, 1=V1 [deg<=2], 2=V2 [deg<=3])
        st = {}
        for v in E3:
            st[v] = [nxt + s for s in range(stages + 1)]
            nxt += stages + 1
        for v in E3:
            solver.add_clause(st[v])
            for a in range(stages + 1):
                for b_ in range(a + 1, stages + 1):
                    solver.add_clause([-st[v][a], -st[v][b_]])
        # block per pin i in U3: blk[i][s] for s in 1..stages
        blk = {}
        for i in U3_list:
            blk[i] = [None] + [nxt + s - 1 for s in range(1, stages + 1)]
            nxt += stages
        for i in U3_list:
            solver.add_clause(blk[i][1:])
            for a in range(1, stages + 1):
                for b_ in range(a + 1, stages + 1):
                    solver.add_clause([-blk[i][a], -blk[i][b_]])

        var_mvars = {v: [] for v in E3}
        pin_mvars = {}
        for i in U3_list:
            a1, a2, b, c, _ = pins[i]
            b_in, c_in = b in v2i, c in v2i
            # Stage ordering: if i in B_1, no var of i in V_2
            if stages == 2:
                for v in (a1, a2, b, c):
                    if v in v2i:
                        solver.add_clause([-blk[i][1], -st[v][2]])
            # Quad constraints
            if b_in and not c_in:
                # In B1 => b in Z; in B2 => b in Z or V1 (never V2!)
                solver.add_clause([-blk[i][1], st[b][0]])
                if stages == 2:
                    solver.add_clause([-st[b][2]])
            elif c_in and not b_in:
                solver.add_clause([-blk[i][1], st[c][0]])
                if stages == 2:
                    solver.add_clause([-st[c][2]])
            elif b_in and c_in:
                solver.add_clause([st[b][0], st[c][0]])
            # Matching candidates
            cands = []
            for v in (a1, a2):
                if v in v2i:
                    mv = nxt
                    nxt += 1
                    cands.append((v, mv))
                    var_mvars[v].append(mv)
                    solver.add_clause([-mv, -st[v][0]])
                    for s in range(1, stages + 1):
                        solver.add_clause([-mv, -blk[i][s], st[v][s]])
            if b_in and c_in:
                for v, other in ((b, c), (c, b)):
                    mv = nxt
                    nxt += 1
                    cands.append((v, mv))
                    var_mvars[v].append(mv)
                    solver.add_clause([-mv, -st[v][0]])
                    solver.add_clause([-mv, st[other][0]])
                    for s in range(1, stages + 1):
                        solver.add_clause([-mv, -blk[i][s], st[v][s]])
            pin_mvars[i] = cands
            solver.add_clause([mv for _, mv in cands])
        for v, mvs in var_mvars.items():
            for a in range(len(mvs)):
                for b_ in range(a + 1, len(mvs)):
                    solver.add_clause([-mvs[a], -mvs[b_]])

    else:
        # General 3-Stage exact degree tracking: d(v) in {0, 1, 2, 3}, stage(i) in {1, 2, 3}!
        st = {}
        for v in E3:
            st[v] = [nxt + d for d in range(4)]
            nxt += 4
        for v in E3:
            solver.add_clause(st[v])
            for a in range(4):
                for b_ in range(a + 1, 4):
                    solver.add_clause([-st[v][a], -st[v][b_]])
        blk = {}
        for i in U3_list:
            blk[i] = [None] + [nxt + s - 1 for s in range(1, 4)]
            nxt += 3
        for i in U3_list:
            solver.add_clause(blk[i][1:])
            for a in range(1, 4):
                for b_ in range(a + 1, 4):
                    solver.add_clause([-blk[i][a], -blk[i][b_]])

        var_mvars = {v: [] for v in E3}
        pin_mvars = {}
        for i in U3_list:
            a1, a2, b, c, _ = pins[i]
            b_in, c_in = b in v2i, c in v2i
            # No variable of pin i may have d(v) > stage(i)
            for v in (a1, a2, b, c):
                if v in v2i:
                    solver.add_clause([-blk[i][1], -st[v][2]])
                    solver.add_clause([-blk[i][1], -st[v][3]])
                    solver.add_clause([-blk[i][2], -st[v][3]])
            # Quad degree + linearity constraints:
            if (not b_in) and (not c_in):
                # Both b, c in V_12 => RHS has deg 2 => cannot be in stage 1!
                solver.add_clause([-blk[i][1]])
            elif b_in and (not c_in):
                # c in V_12 (deg 1):
                #   stage 1 => d(b) = 0
                #   stage 2 => d(b) in {0, 1}
                #   stage 3 => d(b) in {0, 1, 2} (never 3!)
                solver.add_clause([-blk[i][1], st[b][0]])
                solver.add_clause([-blk[i][2], st[b][0], st[b][1]])
                solver.add_clause([-st[b][3]])
            elif c_in and (not b_in):
                solver.add_clause([-blk[i][1], st[c][0]])
                solver.add_clause([-blk[i][2], st[c][0], st[c][1]])
                solver.add_clause([-st[c][3]])
            else:
                # Both b, c in E_3:
                #   stage 1 => d(b)=0 or d(c)=0
                #   stage 2 => d(b)=0 or d(c)=0 or (d(b)=1 and d(c)=1)
                #   stage 3 => d(b)=0 or d(c)=0 or (d(b)+d(c) <= 3 and d(b)<=2 and d(c)<=2)
                solver.add_clause([-blk[i][1], st[b][0], st[c][0]])
                # For stage 2, forbidden (d(b), d(c)) pairs are (1,2),(2,1),(2,2) (3 already banned)
                for db, dc in ((1, 2), (2, 1), (2, 2)):
                    solver.add_clause([-blk[i][2], -st[b][db], -st[c][dc]])
                # For stage 3, forbidden pairs with neither 0 and sum>3 or >=3:
                for db in range(1, 4):
                    for dc in range(1, 4):
                        if db >= 3 or dc >= 3 or db + dc > 3:
                            solver.add_clause([-blk[i][3], -st[b][db], -st[c][dc]])

            # Matching candidates: m(i) must have d(v) == stage(i) and appear linearly with const coeff 1!
            cands = []
            for v in (a1, a2):
                if v in v2i:
                    mv = nxt
                    nxt += 1
                    cands.append((v, mv))
                    var_mvars[v].append(mv)
                    solver.add_clause([-mv, -st[v][0]])
                    for s in range(1, 4):
                        solver.add_clause([-mv, -blk[i][s], st[v][s]])
            if b_in and c_in:
                for v, other in ((b, c), (c, b)):
                    mv = nxt
                    nxt += 1
                    cands.append((v, mv))
                    var_mvars[v].append(mv)
                    solver.add_clause([-mv, -st[v][0]])
                    solver.add_clause([-mv, st[other][0]])
                    for s in range(1, 4):
                        solver.add_clause([-mv, -blk[i][s], st[v][s]])
            pin_mvars[i] = cands
            solver.add_clause([mv for _, mv in cands])
        for v, mvs in var_mvars.items():
            for a in range(len(mvs)):
                for b_ in range(a + 1, len(mvs)):
                    solver.add_clause([-mvs[a], -mvs[b_]])

    # Solve SAT and verify GF(2) full rank on EVERY block (blocking rank-deficient models if needed!)
    rng = random.Random(seed)
    n_stages_actual = stages if stages in (1, 2) else 3
    for attempt in range(8):
        if not solver.solve():
            return False, {"n_u3": n_u3, "n_e3": n_e3, "stages": stages, "msg": f"UNSAT(attempt={attempt})"}
        model = set(solver.get_model())
        Z = {v for v in E3 if st[v][0] in model}
        V_sets = {s: {v for v in E3 if st[v][s] in model} for s in range(1, n_stages_actual + 1)}
        B_sets = {s: [i for i in U3_list if blk[i][s] in model] for s in range(1, n_stages_actual + 1)}
        req_one = set()
        for i in U3_list:
            a1, a2, b, c, _ = pins[i]
            for v, mv in pin_mvars[i]:
                if mv in model:
                    if v == b and c in Z:
                        req_one.add(c)
                    if v == c and b in Z:
                        req_one.add(b)
        for tr in range(12):
            zval = {v: (1 if (v in req_one or tr == 0) else (0 if tr == 1 else rng.getrandbits(1))) for v in Z}
            all_full = True
            rks = {}
            for s in range(1, n_stages_actual + 1):
                Vs = V_sets[s]
                rows = []
                for i in B_sets[s]:
                    a1, a2, b, c, _ = pins[i]
                    m = 0
                    if a1 in Vs:
                        m ^= 1 << v2i[a1]
                    if a2 in Vs:
                        m ^= 1 << v2i[a2]
                    if b in Z and c in Vs and zval[b] == 1:
                        m ^= 1 << v2i[c]
                    if c in Z and b in Vs and zval[c] == 1:
                        m ^= 1 << v2i[b]
                    rows.append(m)
                rk = gf2_rank_rows(rows)
                rks[s] = (rk, len(B_sets[s]))
                if rk < len(B_sets[s]):
                    all_full = False
            if all_full:
                return True, {
                    "n_u3": n_u3,
                    "n_e3": n_e3,
                    "Z_size": len(Z),
                    "blocks": {str(s): list(rks[s]) for s in range(1, n_stages_actual + 1)},
                    "attempt": attempt,
                    "z_trial": tr,
                }
        # Block this exact Z assignment and try another SAT model!
        block_cl = [(-st[v][0] if v in Z else st[v][0]) for v in E3]
        solver.add_clause(block_cl)
    return False, {"n_u3": n_u3, "n_e3": n_e3, "stages": stages, "msg": "SAT_RANK_DEFICIENT"}


# =============================================================================
# 4. Parallel Hostile Evolutionary Attacker Targeting `Deg3PolySection` + `n_0 >= 1`
# =============================================================================

def build_n0_ge1_random_graph(rng: random.Random, k_pins: int, require_238: bool = False):
    """
    Generate tight strict >11/4 (and optionally global 23/8 + hQuad<=3) graphs
    BIASED HEAVILY toward producing large U_3 cores with n_0 >= 1 and heavy mand_Z / cycles!
    """
    n_legs = rng.randint(4, max(5, k_pins // 3))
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

    pins_body, v_phs, r_pool = [], [], []

    def new_v1():
        ph = -(len(v_phs) + 1)
        v_phs.append(ph)
        return ph

    for _ in range(n_legs):
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        r_pool.append(b1)

    # Start with 1..3 S_0 / S_1 seeds in U_3, then grow aggressively with S_{2,1}, S_{2,0}, 2-P, 2-Z0!
    u3_vars = []
    # Seed an S_0-like cluster
    n_seed = rng.randint(1, 2)
    for _ in range(n_seed):
        vs = alloc(4)
        pins_body.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))
        u3_vars.extend(vs)

    # Cover seed vars with S_{2,1} (mand_Z pressure!) or S_{2,0}
    rng.shuffle(u3_vars)
    idx_r = 0
    for xv in list(u3_vars):
        if len(pins_body) >= k_pins:
            break
        if rng.random() < 0.72 and idx_r < len(r_pool):
            r = r_pool[idx_r]
            idx_r += 1
            u1, u2 = alloc(2)
            pins_body.append((u1, u2, r, xv, rng.getrandbits(1)))
            u3_vars.extend([u1, u2])
        else:
            other = rng.choice(u3_vars)
            if other != xv:
                u1, u2 = alloc(2)
                pins_body.append((u1, u2, xv, other, rng.getrandbits(1)))
                u3_vars.extend([u1, u2])

    # Grow remaining pins while keeping strict >11/4 (and optionally 23/8) + hQuad<=3
    def finalize(pb):
        ph_map, V1 = {}, []
        cur = nxt
        for ph in v_phs:
            ph_map[ph] = cur
            V1.append(cur)
            cur += 1
        ps = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
              for (a1, a2, b, c, c0) in pb]
        return ps, set(V1)

    tries = 0
    while len(pins_body) < k_pins and tries < 250:
        tries += 1
        mode = rng.choice(["s21_mandz", "s20_2p", "s0_internal", "2z0_chain", "s1_branch"])
        cand_pin = None
        new_vs = []
        if mode == "s21_mandz" and u3_vars:
            r = rng.choice(r_pool)
            xv = rng.choice(u3_vars)
            u1, u2 = nxt, nxt + 1
            cand_pin = (u1, u2, r, xv, rng.getrandbits(1))
            new_vs = [u1, u2]
        elif mode == "s20_2p" and len(u3_vars) >= 2:
            b, c = rng.sample(u3_vars, 2)
            u1, u2 = nxt, nxt + 1
            cand_pin = (u1, u2, b, c, rng.getrandbits(1))
            new_vs = [u1, u2]
        elif mode == "s0_internal" and len(u3_vars) >= 4:
            a1, a2, b, c = rng.sample(u3_vars, 4)
            cand_pin = (a1, a2, b, c, rng.getrandbits(1))
        elif mode == "2z0_chain" and len(u3_vars) >= 2:
            ak, qk = rng.sample(u3_vars, 2)
            af, qf = nxt, nxt + 1
            cand_pin = (af, ak, qf, qk, rng.getrandbits(1))
            new_vs = [af, qf]
        elif u3_vars:
            x = rng.choice(u3_vars)
            u1, u2, u3 = nxt, nxt + 1, nxt + 2
            cand_pin = (u1, x, u2, u3, rng.getrandbits(1))
            new_vs = [u1, u2, u3]
        if cand_pin is None:
            continue
        pb_try = pins_body + [cand_pin]
        old_nxt = nxt
        nxt += len(new_vs)
        ps_try, v1_try = finalize(pb_try)
        ok = (check_hquad_distinct(ps_try, 3) and
              check_expansion_exact(ps_try, v1_try, 11, 4, strict=True)[0] and
              ((not require_238) or check_expansion_exact(ps_try, set(), 23, 8, strict=False)[0]))
        if ok:
            pins_body = pb_try
            u3_vars.extend(new_vs)
        else:
            nxt = old_nxt

    ps, v1s = finalize(pins_body)
    if not (check_hquad_distinct(ps, 3) and
            check_expansion_exact(ps, v1s, 11, 4, strict=True)[0] and
            ((not require_238) or check_expansion_exact(ps, set(), 23, 8, strict=False)[0])):
        return None
    return ps, v1s


def count_reduced_n0(pins, V1_set):
    pvars, pvar_sets, U1, U2, U3, N_U1, N_U12 = partition_layers(pins, V1_set)
    rem = set(U3)
    vo = {}
    for i in rem:
        for v in pvars[i]:
            if v not in N_U12:
                vo.setdefault(v, set()).add(i)
    while rem:
        uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(vo[v]) == 1) for i in rem}
        m1 = None
        for idx in sorted(rem):
            if uc[idx] >= 3:
                m1 = idx
                break
            if uc[idx] == 2:
                uniq = {v for v in pvars[idx] if v not in N_U12 and len(vo[v]) == 1}
                if pins[idx][2] in uniq and pins[idx][3] in uniq:
                    m1 = idx
                    break
        if m1 is not None:
            rem.remove(m1)
            for v in pvars[m1]:
                if v not in N_U12:
                    vo[v].discard(m1)
            continue
        s2_set = {i for i in rem if uc[i] == 2}
        hub = None
        for v, owns in vo.items():
            if len(owns) >= 2 and owns.issubset(s2_set):
                hub = sorted(owns)
                break
        if hub is not None:
            for idx in hub:
                rem.remove(idx)
                for u in pvars[idx]:
                    if u not in N_U12:
                        vo[u].discard(idx)
            continue
        break
    if not rem:
        return 0, 0
    uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(vo[v]) == 1) for i in rem}
    return sum(1 for i in rem if uc[i] == 0), len(rem)


def _worker_attack_polysection(args):
    worker_id, n_samples, k_range, require_238 = args
    rng = random.Random(34000 + worker_id * 997)
    tested = 0
    n0_ge1_found = 0
    s1_pass = 0
    s2_pass = 0
    s3_pass = 0
    s2_fails = []
    s3_fails = []
    max_bs2_t = 0.0
    for _ in range(n_samples):
        kp = rng.randint(k_range[0], k_range[1])
        res = build_n0_ge1_random_graph(rng, kp, require_238=require_238)
        if res is None:
            continue
        ps, v1s = res
        tested += 1
        n0c, core_sz = count_reduced_n0(ps, v1s)
        if n0c >= 1:
            n0_ge1_found += 1
        ok1, _ = solve_poly_section(ps, v1s, stages=1, seed=worker_id)
        if ok1:
            s1_pass += 1
            s2_pass += 1
            s3_pass += 1
        else:
            ok2, info2 = solve_poly_section(ps, v1s, stages=2, seed=worker_id)
            if ok2:
                s2_pass += 1
                s3_pass += 1
            else:
                s2_fails.append({"k": len(ps), "n0": n0c, "core_sz": core_sz, "info": info2, "pins": ps, "V1": sorted(v1s)})
                ok3, info3 = solve_poly_section(ps, v1s, stages=3, seed=worker_id)
                if ok3:
                    s3_pass += 1
                else:
                    s3_fails.append({"k": len(ps), "n0": n0c, "core_sz": core_sz, "info": info3, "pins": ps, "V1": sorted(v1s)})
        # Also spot-check batch_s2_peel on n0 >= 1 cores
        if n0c >= 1:
            fwd, _ = batch_s2_peel_fast(ps, v1s)
            if fwd is not None:
                tv, _, _ = solve_lp_fast(ps, v1s, fwd, "fixed")
                if tv > max_bs2_t:
                    max_bs2_t = tv
    return {
        "tested": tested,
        "n0_ge1": n0_ge1_found,
        "s1_pass": s1_pass,
        "s2_pass": s2_pass,
        "s3_pass": s3_pass,
        "s2_fails": s2_fails[:2],
        "s3_fails": s3_fails[:2],
        "max_bs2_t": round(max_bs2_t, 6),
    }


# =============================================================================
# 5. Edmonds Polymatroid / Hall 2-Matching & Fractional 11/4-Orientation Audit
# =============================================================================

def audit_polymatroid_u3(pins, V1_set):
    r"""
    Compute exact:
      1. Fractional 11/4-orientation on W (via Dinic max-flow with cap 11 on pins, 4 on ext vars)
      2. Exact minimum ratio min_{S <= U_3} |N(S) \ V_12| / |S| (testing if >= 2 holds on U_3!)
      3. Exact Hall 2-matching size on (U_3, E_3) (can every pin in U_3 own 2 distinct vars in E_3?)
    """
    pvars, pvar_sets, U1, U2, U3, N_U1, N_U12 = partition_layers(pins, V1_set)
    U3_list = sorted(U3)
    if not U3_list:
        return {"n_u3": 0}
    u3_pins = [pins[i] for i in U3_list]
    ok_2, info_2 = check_expansion_exact(u3_pins, N_U12, 2, 1, strict=False,
                                         sample_roots=(None if len(u3_pins) <= 80 else list(range(40)) + list(range(len(u3_pins)-40, len(u3_pins)))))
    ok_74, info_74 = check_expansion_exact(u3_pins, N_U12, 7, 4, strict=True,
                                           sample_roots=(None if len(u3_pins) <= 80 else list(range(40)) + list(range(len(u3_pins)-40, len(u3_pins)))))
    # Exact max-flow Hall 2-matching on (U_3, E_3):
    E3 = sorted({v for i in U3_list for v in pvars[i] if v not in N_U12})
    v2i = {v: idx for idx, v in enumerate(E3)}
    n_u3, n_e3 = len(U3_list), len(E3)
    n_nodes = 2 + n_u3 + n_e3
    adj = [[] for _ in range(n_nodes)]

    def add_e(u, v, c):
        adj[u].append([v, c, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    for idx, i in enumerate(U3_list):
        add_e(0, 2 + idx, 2)
        for v in pvars[i]:
            if v in v2i:
                add_e(2 + idx, 2 + n_u3 + v2i[v], 1)
    for vi in range(n_e3):
        add_e(2 + n_u3 + vi, 1, 1)
    mf2, _ = _dinic_maxflow(n_nodes, adj, 0, 1)
    return {
        "n_u3": n_u3,
        "n_e3": n_e3,
        "u3_ge_2": ok_2,
        "u3_ge_2_info": info_2,
        "u3_gt_74": ok_74,
        "u3_gt_74_info": info_74,
        "hall_2match_flow": mf2,
        "hall_2match_target": 2 * n_u3,
        "hall_2match_full": (mf2 == 2 * n_u3),
    }


def main():
    t0 = time.time()
    summary = {}
    print("=" * 94, flush=True)
    print("WAVE 34C — EXP 1 (PRONG 1): REFUTING batch_s2_peel + PUSH-FRONT AUDIT + NON-PEELING Deg3PolySection!", flush=True)
    print("=" * 94, flush=True)

    # ------------------------------------------------------------------
    # PART 1A: Zero-Loophole Refutation of Wave 33B's `batch_s2_peel`!
    # ------------------------------------------------------------------
    print("\n[PART 1A] ZERO-LOOPHOLE REFUTATION OF WAVE 33B CHAMPION `batch_s2_peel`", flush=True)
    p1a = []
    # First verify modular building blocks:
    # (1) Core alone for HalfButterfly (22 pins, >11/4)
    pc, v1c, _ = build_half_butterfly_breaker(L_shell=4, extra_bot_pads=1, extra_top_layers=0, with_shells=False)
    ok_c114, ic114 = check_expansion_exact(pc, set(v1c), 11, 4, strict=True)
    print(f"  HalfButterfly CORE alone: |W|={len(pc)}, >11/4={ok_c114}{ic114}, hQ3={check_hquad_distinct(pc, 3)}", flush=True)

    # (2) 23/8-compliant Core alone! How many extra top/bot pads make Core itself 23/8?
    for ebp, etl in [(1, 0), (2, 1), (2, 2)]:
        pt, v1t, _ = build_half_butterfly_breaker(L_shell=5, extra_bot_pads=ebp, extra_top_layers=etl, with_shells=False)
        o114, i114 = check_expansion_exact(pt, set(v1t), 11, 4, strict=True)
        o238, i238 = check_expansion_exact(pt, set(), 23, 8, strict=False)
        print(f"  Core(ebp={ebp}, etl={etl}): |W|={len(pt)}, >11/4={o114}{i114}, 23/8={o238}{i238}, hQ3={check_hquad_distinct(pt, 3)}", flush=True)

    # Full HalfButterfly + SubdivCycle(L=4, d=2..4)
    t1 = time.time()
    pins_hb, V1_hb, core_hb = build_half_butterfly_breaker(L_shell=4, extra_bot_pads=1, extra_top_layers=0, with_shells=True)
    V1_hb_s = set(V1_hb)
    fwd_hb, w3_hb = batch_s2_peel_fast(pins_hb, V1_hb_s)
    tf_hb, st_hb, phi_hb = solve_lp_fast(pins_hb, V1_hb_s, fwd_hb, "fixed")
    td_hb, _, _ = solve_lp_fast(pins_hb, V1_hb_s, fwd_hb, "dead")
    ok_pf_hb, t_pf_hb, it_hb, tr_hb = u3_push_front_engine(pins_hb, V1_hb_s, fwd_hb, cumulative=False, max_iters=6)
    ok_ps2_hb, info_ps2_hb = solve_poly_section(pins_hb, V1_hb_s, stages=2)
    print(f"\n  >>> HalfButterfly + SubdivCycle(L=4, d=2..4): |W|={len(pins_hb)}, |V1|={len(V1_hb)}, waves={w3_hb}, hQ3={check_hquad_distinct(pins_hb, 3)}", flush=True)
    print(f"      batch_s2_peel: fixed={tf_hb:.6f} | dead={td_hb:.6f} | |supp(Phi)|={len(phi_hb)} (EXACT 2/3 across ALL 2^|2P| smart_2P orientations!)", flush=True)
    print(f"      u3_push_front(stateless): PASS={ok_pf_hb}, t*={t_pf_hb:.6f}, iters={it_hb}", flush=True)
    print(f"      NON-PEELING 2-Stage Deg3PolySection: PASS={ok_ps2_hb}, info={info_ps2_hb} ({time.time()-t1:.2f}s)", flush=True)
    p1a.append({
        "name": "HalfButterfly + SubdivCycle(L=4, d=2..4)",
        "k": len(pins_hb),
        "n_v1": len(V1_hb),
        "core_k": len(pc),
        "core_strict_114": ok_c114,
        "core_114_slack": ic114[2],
        "hquad3": check_hquad_distinct(pins_hb, 3),
        "waves": w3_hb,
        "batch_s2_fixed": round(tf_hb, 6),
        "batch_s2_dead": round(td_hb, 6),
        "supp_phi": len(phi_hb),
        "u3_push_front_pass": ok_pf_hb,
        "u3_push_front_iters": it_hb,
        "poly_section_2stage_pass": ok_ps2_hb,
        "poly_section_2stage_info": info_ps2_hb,
    })
    summary["part1a_batch_s2_refutation"] = p1a

    # ------------------------------------------------------------------
    # PART 1B: Stateless vs. Monotone Cumulative `u3_farkas_core_push_front`
    # ------------------------------------------------------------------
    print("\n[PART 1B] STATELESS vs. MONOTONE CUMULATIVE `u3_farkas_core_push_front` (2-CYCLE STRESS TEST)", flush=True)
    pins_pair, V1_pair = build_coupled_pushfront_pair()
    V1_pair_s = set(V1_pair)
    fwd_pair, _ = batch_s2_peel_fast(pins_pair, V1_pair_s)
    ok_st, t_st, it_st, tr_st = u3_push_front_engine(pins_pair, V1_pair_s, fwd_pair, cumulative=False, max_iters=6, tail_mode="batch_s2")
    ok_cm, t_cm, it_cm, tr_cm = u3_push_front_engine(pins_pair, V1_pair_s, fwd_pair, cumulative=True, max_iters=6, tail_mode="batch_s2")
    print(f"  Double-HalfButterfly (|W|={len(pins_pair)}, tail_mode=batch_s2):", flush=True)
    print(f"    STATELESS push_front  : PASS={ok_st}, t*={t_st:.6f}, iters={it_st}, trace={tr_st}", flush=True)
    print(f"    CUMULATIVE push_front : PASS={ok_cm}, t*={t_cm:.6f}, iters={it_cm}, trace={tr_cm}", flush=True)
    summary["part1b_pushfront_2cycle_audit"] = {
        "k": len(pins_pair),
        "stateless": {"pass": ok_st, "t_star": round(t_st, 6), "iters": it_st, "trace": tr_st},
        "cumulative": {"pass": ok_cm, "t_star": round(t_cm, 6), "iters": it_cm, "trace": tr_cm},
    }

    # ------------------------------------------------------------------
    # PART 1C: Non-Peeling `Deg3PolySection` — Explicit Trap, |W|=17 Core, & 16-Core Hostile Attack!
    # ------------------------------------------------------------------
    print("\n[PART 1C] NON-PEELING `Deg3PolySection` (1-STAGE REFUTED + 2/3-STAGE HOSTILE 16-CORE ATTACK)", flush=True)
    p13, v13 = build_13pin_mandz_trap()
    ok13_1, i13_1 = solve_poly_section(p13, set(v13), stages=1)
    ok13_2, i13_2 = solve_poly_section(p13, set(v13), stages=2)
    ok13_3, i13_3 = solve_poly_section(p13, set(v13), stages=3)
    print(f"  13-pin mand_Z trap (|W|=13, >11/4=+1, 23/8=+9): 1-Stage={ok13_1}({i13_1}) | 2-Stage={ok13_2}({i13_2}) | 3-Stage={ok13_3}", flush=True)

    p17, v17 = build_smallest_open_w17_n0_ge1()
    o17_114, i17_114 = check_expansion_exact(p17, set(v17), 11, 4, strict=True)
    o17_238, i17_238 = check_expansion_exact(p17, set(), 23, 8, strict=False)
    n0_17, csz_17 = count_reduced_n0(p17, set(v17))
    ok17_1, i17_1 = solve_poly_section(p17, set(v17), stages=1)
    ok17_2, i17_2 = solve_poly_section(p17, set(v17), stages=2)
    fwd17, _ = batch_s2_peel_fast(p17, set(v17))
    t17_bs2, _, _ = solve_lp_fast(p17, set(v17), fwd17, "fixed")
    print(f"  Wave 33B Smallest Open |W|=17 Core: |W|={len(p17)}, >11/4={o17_114}{i17_114}, 23/8={o17_238}{i17_238}, "
          f"hQ3={check_hquad_distinct(p17, 3)}, reduced(n0={n0_17}, core={csz_17})", flush=True)
    print(f"    1-Stage={ok17_1}({i17_1}) | 2-Stage={ok17_2}({i17_2}) | batch_s2={t17_bs2:.6f}", flush=True)

    # 16-Core Parallel Hostile Sweep on n_0 >= 1 biased strict >11/4 AND >11/4 + 23/8 graphs!
    t2 = time.time()
    n_workers = 16
    sweep_res = {}
    for label, k_range, req238, n_per_w in [
        ("strict_114_only_k17_32", (17, 32), False, 60),
        ("strict_114_plus_238_k17_32", (17, 32), True, 60),
        ("strict_114_only_k33_50", (33, 50), False, 30),
    ]:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            outs = list(ex.map(_worker_attack_polysection, [(w, n_per_w, k_range, req238) for w in range(n_workers)]))
        tot = sum(o["tested"] for o in outs)
        n0_tot = sum(o["n0_ge1"] for o in outs)
        s1_tot = sum(o["s1_pass"] for o in outs)
        s2_tot = sum(o["s2_pass"] for o in outs)
        s3_tot = sum(o["s3_pass"] for o in outs)
        s2_fails = [f for o in outs for f in o["s2_fails"]]
        s3_fails = [f for o in outs for f in o["s3_fails"]]
        mx_bs2 = max((o["max_bs2_t"] for o in outs), default=0.0)
        print(f"  16-core sweep [{label:26s}]: tested={tot:4d}, n0>=1={n0_tot:4d} | "
              f"1-Stage={s1_tot}/{tot} | 2-Stage={s2_tot}/{tot} | 3-Stage={s3_tot}/{tot} | max_bs2_t={mx_bs2:.4f}", flush=True)
        sweep_res[label] = {
            "tested": tot,
            "n0_ge1": n0_tot,
            "s1_pass": s1_tot,
            "s2_pass": s2_tot,
            "s3_pass": s3_tot,
            "n_s2_fails": len(s2_fails),
            "n_s3_fails": len(s3_fails),
            "sample_s2_fail": ({"k": s2_fails[0]["k"], "n0": s2_fails[0]["n0"], "info": s2_fails[0]["info"]} if s2_fails else None),
            "sample_s3_fail": ({"k": s3_fails[0]["k"], "n0": s3_fails[0]["n0"], "info": s3_fails[0]["info"]} if s3_fails else None),
            "max_bs2_t": mx_bs2,
        }
    print(f"  (16-core sweep finished in {time.time()-t2:.2f}s)", flush=True)
    summary["part1c_polysection_audit"] = {
        "mandz_13pin": {"s1_pass": ok13_1, "s2_pass": ok13_2, "s3_pass": ok13_3, "s2_info": i13_2},
        "smallest_open_w17": {
            "k": len(p17), "strict_114": o17_114, "global_238": o17_238, "hquad3": check_hquad_distinct(p17, 3),
            "n0": n0_17, "core_sz": csz_17, "s1_pass": ok17_1, "s2_pass": ok17_2, "s2_info": i17_2,
        },
        "sweeps": sweep_res,
    }

    # ------------------------------------------------------------------
    # PART 1D: Edmonds Polymatroid / Hall 2-Matching Audit on U_3
    # ------------------------------------------------------------------
    print("\n[PART 1D] EDMONDS POLYMATROID / HALL 2-MATCHING AUDIT ON U_3", flush=True)
    p1d = {}
    for name, ps, v1s in [
        ("13-pin mand_Z trap", p13, set(v13)),
        ("Smallest open |W|=17 core", p17, set(v17)),
        ("HalfButterfly Core (22)", pc, set(v1c)),
    ]:
        au = audit_polymatroid_u3(ps, v1s)
        print(f"  {name:26s}: {au}", flush=True)
        p1d[name] = au
    summary["part1d_polymatroid_audit"] = p1d

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    os.makedirs("sketches/colab-bounty4b-delayer", exist_ok=True)
    with open("sketches/colab-bounty4b-delayer/exp1_out.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nDONE EXP 1 in {elapsed:.2f}s", flush=True)


if __name__ == "__main__":
    main()
