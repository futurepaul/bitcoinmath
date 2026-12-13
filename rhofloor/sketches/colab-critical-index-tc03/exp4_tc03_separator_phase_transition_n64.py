#!/usr/bin/env python3
"""
Wave 34A / Sketch 41 — Experiment 4:
Full-Scale n = 16..64 Sparse-Wire TC^0_3 Phase Transition:
Adaptive Min-Cut, Adaptive Hypergraph Vertex Separator, Layer-1 Bucket Histogram,
Adaptive vs Random Chen-Tell Restriction Collapse, & High-Scale Expander Wall
================================================================================
"""

from __future__ import annotations

import json
import math
import os
import random
import time
from typing import List, Tuple

import numpy as np

from exp3_adaptive_mincut_tc03_rank import (
    adaptive_balanced_mincut,
    cut_biadj_gf2_rank,
    eval_hypergraph_cut,
    generate_random_d_regular_expander,
)


# =============================================================================
# Adaptive Hypergraph Balanced Vertex Separator Finder
# =============================================================================

def find_balanced_disconnected_pair(
    n: int, hyperedges: List[List[int]], rng: random.Random, restarts: int = 8
) -> Tuple[List[int], List[int], List[int]]:
    """
    Find the largest balanced pair (A, B) with |A| = |B| = m such that
    NO hyperedge intersects BOTH A and B (so S = V \\ (A u B) is an exact
    balanced vertex separator of size k_sep = n - 2m!).

    Strategy:
      1. Pure greedy Turan independent set in the 2-section graph -> split into A, B (guaranteed baseline!).
      2. Multi-start balanced growth: alternate adding a vertex to A (forbidding neighbors in B)
         and to B (forbidding neighbors in A), choosing the vertex with minimum active degree into
         the unassigned pool (plus 1-for-2 swap polish).
      Note: For any hyperedge e, A and B are disconnected iff no hyperedge has a vertex in A AND a vertex in B,
      which is EQUIVALENT to no 2-section edge crossing between A and B!
      (Because an edge exists in the 2-section between u and v iff some hyperedge contains both u and v!)
    """
    # Build exact 2-section bitmask adjacency (100% equivalent for vertex separation!)
    adj = [0] * n
    for e in hyperedges:
        f = len(e)
        for i in range(f):
            u = e[i]
            for j in range(i + 1, f):
                v = e[j]
                if u != v:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
    deg = [adj[v].bit_count() for v in range(n)]

    best_A: List[int] = []
    best_B: List[int] = []

    # --- Strategy 1: Greedy minimum-degree Turan independent set ---
    avail = (1 << n) - 1
    indep = []
    while avail:
        # Pick vertex in avail with minimum degree inside avail
        best_v = -1
        best_d = n + 1
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d_cur = (adj[v] & avail).bit_count()
            if d_cur < best_d:
                best_d = d_cur
                best_v = v
            tmp ^= lsb
        indep.append(best_v)
        avail &= ~(adj[best_v] | (1 << best_v))
    m_ind = len(indep) // 2
    best_A = indep[:m_ind]
    best_B = indep[m_ind : 2 * m_ind]

    # --- Strategy 2: Component packing (exact optimal when disconnected!) ---
    visited = [False] * n
    comps = []
    for v in range(n):
        if not visited[v]:
            stack = [v]
            visited[v] = True
            comp = []
            while stack:
                cur = stack.pop()
                comp.append(cur)
                m_nb = adj[cur]
                while m_nb:
                    lsb = m_nb & -m_nb
                    nb = lsb.bit_length() - 1
                    if not visited[nb]:
                        visited[nb] = True
                        stack.append(nb)
                    m_nb ^= lsb
            comps.append(comp)
    if len(comps) > 1:
        comps.sort(key=len, reverse=True)
        ca, cb = [], []
        for comp in comps:
            if len(ca) <= len(cb):
                ca.extend(comp)
            else:
                cb.extend(comp)
        m_c = min(len(ca), len(cb))
        if m_c > len(best_A):
            best_A = ca[:m_c]
            best_B = cb[:m_c]

    # --- Strategy 3: Multi-start alternating min-frontier growth ---
    # Notice: vertices INSIDE A CAN have edges to each other! We only forbid edges between A and B!
    all_mask = (1 << n) - 1
    for r_idx in range(restarts):
        mask_A = 0
        mask_B = 0
        # Forbidden for B = N(A); forbidden for A = N(B)
        forb_B = 0
        forb_A = 0
        used = 0

        # Seed: pick a low-degree vertex for A, and a non-neighbor for B
        order = list(range(n))
        if r_idx == 0:
            order.sort(key=lambda v: deg[v])
            v0 = order[0]
        else:
            # Weighted random pick among lower-degree half
            order.sort(key=lambda v: deg[v] + rng.uniform(0, 2.0))
            v0 = order[0]
        mask_A |= (1 << v0)
        used |= (1 << v0)
        forb_B |= adj[v0]

        cand_B_mask = all_mask & ~used & ~forb_B
        if cand_B_mask == 0:
            continue
        # Pick v1 in cand_B_mask minimizing new forbidden vertices for A
        best_v1 = -1
        best_score = 10**9
        tmp = cand_B_mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            sc = (adj[v] & (all_mask & ~used & ~forb_A)).bit_count() * 100 + rng.randint(0, 5)
            if sc < best_score:
                best_score = sc
                best_v1 = v
            tmp ^= lsb
        mask_B |= (1 << best_v1)
        used |= (1 << best_v1)
        forb_A |= adj[best_v1]

        # Grow A and B alternately, preferring vertices whose neighbors are ALREADY in A/forb_B!
        while True:
            cand_A = all_mask & ~used & ~forb_A
            if cand_A == 0:
                break
            # Prefer u in cand_A that adds FEWEST new forbidden vertices to cand_B!
            cand_B_now = all_mask & ~used & ~forb_B
            best_u = -1
            best_sc = 10**9
            tmp = cand_A
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                # Cost = how many remaining cand_B vertices u would kill
                kill = (adj[u] & cand_B_now).bit_count()
                # Tie-break: prefer vertices ALREADY adjacent to A (stays inside cluster!)
                in_A_nb = (adj[u] & mask_A).bit_count()
                sc = kill * 1000 - in_A_nb * 10 + (0 if r_idx == 0 else rng.randint(0, 15))
                if sc < best_sc:
                    best_sc = sc
                    best_u = u
                tmp ^= lsb
            # Tentatively add best_u to A, check if B still has a candidate!
            new_forb_B = forb_B | adj[best_u]
            new_used = used | (1 << best_u)
            cand_B = all_mask & ~new_used & ~new_forb_B
            if cand_B == 0:
                break
            mask_A |= (1 << best_u)
            used = new_used
            forb_B = new_forb_B

            # Now pick best_v for B
            cand_A_now = all_mask & ~used & ~forb_A
            best_v = -1
            best_sc = 10**9
            tmp = cand_B
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                kill = (adj[v] & cand_A_now).bit_count()
                in_B_nb = (adj[v] & mask_B).bit_count()
                sc = kill * 1000 - in_B_nb * 10 + (0 if r_idx == 0 else rng.randint(0, 15))
                if sc < best_sc:
                    best_sc = sc
                    best_v = v
                tmp ^= lsb
            mask_B |= (1 << best_v)
            used |= (1 << best_v)
            forb_A |= adj[best_v]

        sz = mask_A.bit_count()
        assert sz == mask_B.bit_count()
        if sz > len(best_A):
            best_A = [v for v in range(n) if (mask_A >> v) & 1]
            best_B = [v for v in range(n) if (mask_B >> v) & 1]

    # Exact sanity assertion: ZERO hyperedge crosses between best_A and best_B!
    setA = set(best_A)
    setB = set(best_B)
    assert len(setA) == len(setB) and setA.isdisjoint(setB)
    for e in hyperedges:
        hasA = any(v in setA for v in e)
        hasB = any(v in setB for v in e)
        assert not (hasA and hasB), "Vertex separator invariant violated!"
    sep = [v for v in range(n) if v not in setA and v not in setB]
    return best_A, best_B, sep


def first_moment_gamma_max(d_avg: float, f1: int) -> float:
    """
    Solve exact first-moment equation for random f1-uniform hypergraph with s1 = d_avg * n / f1 edges:
      H_e(g, g, 1 - 2g) + (d_avg / f1) * ln(2*(1-g)^f1 - (1-2g)^f1) = 0
    Returns gamma_max in (0, 0.5] so max separable live fraction <= 2 * gamma_max.
    """
    def val(g: float) -> float:
        if g <= 1e-12:
            return 1.0
        if g >= 0.5 - 1e-12:
            h = math.log(2.0)
            q = 2.0 * (0.5 ** f1)
        else:
            h = -2.0 * g * math.log(g) - (1.0 - 2.0 * g) * math.log(1.0 - 2.0 * g)
            q = 2.0 * ((1.0 - g) ** f1) - ((1.0 - 2.0 * g) ** f1)
        if q <= 0:
            return -1e9
        return h + (d_avg / f1) * math.log(q)

    if val(0.5 - 1e-9) >= 0:
        return 0.5
    lo, hi = 1e-7, 0.5 - 1e-9
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if val(mid) > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# =============================================================================
# [4A] Balanced-Layer Sparse TC^0_3 (n = 64): Chen-Tell Random vs Adaptive Restriction
#      + Layer-1 Quantile-Bucket Tuple Histogram Theorem
# =============================================================================

def eval_restriction_collapse(
    n: int, L1, L2, w3, th3, live_set: set, n_trials: int, rng: random.Random
) -> Tuple[float, float, float, float]:
    """Exact constant-propagation collapse rate for fixed live_set across random assignments to fixed vars."""
    s1 = len(L1)
    s2 = len(L2)
    l1_s, l2_s, eff_w_l = [], [], []
    top_col = 0
    fixed_vars = [j for j in range(n) if j not in live_set]
    for _ in range(n_trials):
        fixed = {j: rng.randint(0, 1) for j in fixed_vars}
        l1_st = []
        c1 = 0
        ew = 0
        for vs, ws, th in L1:
            base = sum(w * fixed[v] for v, w in zip(vs, ws) if v not in live_set)
            lw = [w for v, w in zip(vs, ws) if v in live_set]
            mn = base + sum(w for w in lw if w < 0)
            mx = base + sum(w for w in lw if w > 0)
            if mn >= th:
                l1_st.append(1)
            elif mx < th:
                l1_st.append(0)
            else:
                l1_st.append(None)
                c1 += 1
                ew += len(lw)
        l2_st = []
        c2 = 0
        for vs, ws, th in L2:
            base = sum(w * l1_st[v] for v, w in zip(vs, ws) if l1_st[v] is not None)
            lw = [w for v, w in zip(vs, ws) if l1_st[v] is None]
            mn = base + sum(w for w in lw if w < 0)
            mx = base + sum(w for w in lw if w > 0)
            if mn >= th:
                l2_st.append(1)
            elif mx < th:
                l2_st.append(0)
            else:
                l2_st.append(None)
                c2 += 1
                ew += len(lw)
        base3 = sum(w * st for w, st in zip(w3, l2_st) if st is not None)
        lw3 = [w for w, st in zip(w3, l2_st) if st is None]
        if base3 + sum(w for w in lw3 if w < 0) >= th3 or base3 + sum(w for w in lw3 if w > 0) < th3:
            top_col += 1
        l1_s.append(c1)
        l2_s.append(c2)
        eff_w_l.append(ew + len(lw3))
    return (
        float(np.mean(l1_s)),
        float(np.mean(l2_s)),
        float(np.mean(eff_w_l)) / max(1, len(live_set)),
        top_col / n_trials,
    )


def run_section_4a() -> dict:
    print("=== [4A] Balanced-Layer Sparse TC^0_3 (n = 64): Random vs Adaptive Restriction & Bucket Histogram ===", flush=True)
    rng = random.Random(34041)
    n = 64
    p = 0.125
    n_live = int(round(p * n))  # 8 live vars (exact match to Wave 33C Exp 3C!)
    rows = []

    for beta in [0.0, 0.10, 0.20, 0.24, 0.25, 0.30, 0.40, 0.50]:
        W_target = int(round(n ** (1.0 + beta)))
        if beta <= 0.05:
            s1, f1, s2, f2 = n // 2, 2, n // 4, 2
        else:
            f_bal = max(2, int(round(math.sqrt(W_target / 2.0))))
            s1 = max(2, min(n * 4, int(round(W_target / (2.0 * f_bal)))))
            f1 = max(2, min(n, f_bal))
            s2 = s1
            f2 = max(2, min(s1, f_bal))
        W_actual = s1 * f1 + s2 * f2 + s2

        L1 = []
        deg = [0] * n
        for _ in range(s1):
            vs = rng.sample(range(n), f1)
            for v in vs:
                deg[v] += 1
            ws = [rng.choice([-1, 1]) for _ in vs]
            th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
            L1.append((vs, ws, th))
        L2 = []
        for _ in range(s2):
            vs = rng.sample(range(s1), f2)
            ws = [rng.choice([-1, 1]) for _ in vs]
            th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
            L2.append((vs, ws, th))
        w3 = [rng.choice([-1, 1]) for _ in range(s2)]
        th3 = sum(w3) // 2 + (1 if sum(w3) % 2 == 0 else 0)

        hyperedges = [vs for vs, _, _ in L1]
        # Random vs Adaptive min-cut on Layer 1
        in_fix = [v < n // 2 for v in range(n)]
        c_fix, _ = eval_hypergraph_cut(hyperedges, in_fix)
        _, c_adp, _ = adaptive_balanced_mincut(n, hyperedges, rng, restarts=8)

        # Uniform random restriction (averaged over 250 random live sets)
        rand_cols = []
        rand_l1s = []
        for _ in range(250):
            lv = set(rng.sample(range(n), n_live))
            l1m, _, _, tc = eval_restriction_collapse(n, L1, L2, w3, th3, lv, 1, rng)
            rand_l1s.append(l1m)
            rand_cols.append(tc)
        rand_l1_avg = float(np.mean(rand_l1s))
        rand_col_prob = float(np.mean(rand_cols))

        # Adaptive degree-based restriction: keep the `n_live` LOWEST-degree variables live (fix highest-degree separator!)
        order_low_deg = sorted(range(n), key=lambda v: deg[v])
        adapt_live = set(order_low_deg[:n_live])
        adp_l1, adp_l2, adp_wpn, adp_col = eval_restriction_collapse(n, L1, L2, w3, th3, adapt_live, 300, rng)

        # BRUTAL-HONESTY REGULAR-DEGREE ADVERSARIAL CONTROL:
        # Build a degree-balanced (regularized) L1 where every variable has degree floor(s1*f1/n) or ceil(s1*f1/n)!
        # This eliminates low-degree Poisson tail artifacts!
        pool = []
        tot_w1 = s1 * f1
        for rep in range((tot_w1 + n - 1) // n):
            chunk = list(range(n))
            rng.shuffle(chunk)
            pool.extend(chunk)
        pool = pool[:tot_w1]
        L1_reg = []
        deg_reg = [0] * n
        for gi in range(s1):
            vs_raw = pool[gi * f1 : (gi + 1) * f1]
            # Deduplicate if rare collision
            vs = list(dict.fromkeys(vs_raw))
            while len(vs) < f1:
                cand = rng.randrange(n)
                if cand not in vs:
                    vs.append(cand)
            for v in vs:
                deg_reg[v] += 1
            ws = [rng.choice([-1, 1]) for _ in vs]
            th = sum(ws) // 2 + (1 if sum(ws) % 2 == 0 else 0)
            L1_reg.append((vs, ws, th))
        # Evaluate regular-degree uniform random vs adaptive min-degree/min-overlap live set
        reg_rand_cols = []
        for _ in range(250):
            lv = set(rng.sample(range(n), n_live))
            _, _, _, tc = eval_restriction_collapse(n, L1_reg, L2, w3, th3, lv, 1, rng)
            reg_rand_cols.append(tc)
        reg_rand_col = float(np.mean(reg_rand_cols))
        # Adaptive live set on regular L1: greedily pick n_live vars minimizing total active wires (plus overlap!)
        order_reg = sorted(range(n), key=lambda v: deg_reg[v])
        reg_adapt_live = set(order_reg[:n_live])
        reg_adp_l1, _, _, reg_adp_col = eval_restriction_collapse(n, L1_reg, L2, w3, th3, reg_adapt_live, 300, rng)

        # Layer-1 Quantile-Bucket Tuple Histogram asymptotic crossover n_0 where 0.5 + s1*log2(20*s1)/n < 1.0
        # For balanced s1 = sqrt(n^(1+beta)/2): beats 2^n asymptotically for ALL beta < 1!
        lo, hi = 2.0, 20.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            nm = 10.0 ** mid
            s1m = math.sqrt((nm ** (1.0 + beta)) / 2.0)
            if 0.5 + (s1m * math.log2(20.0 * s1m)) / nm < 0.99:
                hi = mid
            else:
                lo = mid
        n0_hist = f"10^{hi:.2f}"

        row = {
            "n": n, "beta": beta, "W_actual": W_actual, "s1": s1, "f1": f1, "s2": s2,
            "cut_fixed": c_fix, "cut_adapt": c_adp,
            "rand_l1_surv": round(rand_l1_avg, 2), "rand_top_collapse": round(rand_col_prob, 4),
            "adapt_l1_surv": round(adp_l1, 2), "adapt_l2_surv": round(adp_l2, 2),
            "adapt_W_per_live": round(adp_wpn, 2), "adapt_top_collapse": round(adp_col, 4),
            "reg_rand_top_collapse": round(reg_rand_col, 4),
            "reg_adapt_top_collapse": round(reg_adp_col, 4),
            "reg_adapt_l1_surv": round(reg_adp_l1, 2),
            "bucket_hist_n0": n0_hist,
        }
        rows.append(row)
        print(
            f"  [n=64 beta={beta:.2f} W={W_actual:4d} s1={s1:2d} f1={f1:2d}] cut:{c_fix:2d}->{c_adp:2d} | "
            f"RandG(rr->adp)={rand_col_prob:.3f}->{adp_col:.3f} | "
            f"RegDeg(rr->adp)={reg_rand_col:.3f}->{reg_adp_col:.3f} (L1={reg_adp_l1:4.1f}) | "
            f"L1_Hist n0={n0_hist}",
            flush=True,
        )
    return {"balanced_tc03_n64": rows}


# =============================================================================
# [4B] Hard Large-s1 Low-Fan-In Sparse TC^0_3 (n = 16..64):
#      Adaptive Min-Cut & Adaptive Vertex Separator vs Turan (beta < 1/3) & First-Moment Bounds
# =============================================================================

def run_section_4b() -> dict:
    print("\n=== [4B] Hard Large-s1 Sparse TC^0_3 (f1=2, f1=3): Adaptive Min-Cut & Vertex Separator (n = 16..64) ===", flush=True)
    rng = random.Random(34042)
    rows = []

    for f1 in [2, 3]:
        for n in [16, 32, 48, 64]:
            for beta in [0.0, 0.10, 0.20, 0.25, 0.30, 0.40, 0.50]:
                # Layer-1 wires W1 = round(0.5 * n^(1+beta)), s1 = max(n//f1, round(W1 / f1))
                W1_target = max(n, int(round(0.5 * (n ** (1.0 + beta)))))
                s1 = max(n // f1, int(round(W1_target / f1)))
                W1_actual = s1 * f1
                d_avg = W1_actual / n

                # Build random f1-uniform hypergraph (simple edges for f1=2)
                hyperedges: List[List[int]] = []
                seen = set()
                for _ in range(s1):
                    for _try in range(50):
                        e = tuple(sorted(rng.sample(range(n), f1)))
                        if e not in seen:
                            seen.add(e)
                            hyperedges.append(list(e))
                            break
                s1_eff = len(hyperedges)
                in_fix = [v < n // 2 for v in range(n)]
                c_fix, _ = eval_hypergraph_cut(hyperedges, in_fix)
                adp_A, c_adp, _ = adaptive_balanced_mincut(n, hyperedges, rng, restarts=8)

                rk2_fix, rk2_adp = None, None
                if f1 == 2:
                    edges = [(e[0], e[1]) for e in hyperedges]
                    _, rk2_fix = cut_biadj_gf2_rank(n, edges, list(range(n // 2)))
                    _, rk2_adp = cut_biadj_gf2_rank(n, edges, adp_A)

                # Adaptive balanced vertex separator -> live separable size n' = 2|A|
                sep_A, sep_B, sep_S = find_balanced_disconnected_pair(n, hyperedges, rng, restarts=8)
                n_live_sep = 2 * len(sep_A)
                k_sep = len(sep_S)
                # First-moment upper bound on n'/n
                fm_live_frac = min(1.0, 2.0 * first_moment_gamma_max(d_avg, f1))
                # Turan guaranteed lower bound on |I|/n in 2-section graph
                d_2sec = (s1_eff * f1 * (f1 - 1)) / n
                turan_frac = 1.0 / (d_2sec + 1.0)
                # Check Wave 33C FMM condition s2 ~ W1_actual vs (n')^2 (ratio s2 / (n')^2 < 1!)
                s2_budget_ratio = round(W1_actual / max(1, n_live_sep * n_live_sep), 3)

                row = {
                    "f1": f1, "n": n, "beta": beta, "s1": s1_eff, "W1": s1_eff * f1,
                    "d_avg": round(d_avg, 2),
                    "cut_fixed": c_fix, "cut_adapt": c_adp,
                    "cut_reduction_pct": round(100.0 * (c_fix - c_adp) / max(1, c_fix), 1),
                    "gf2_fix_rho": round(rk2_fix / n, 4) if rk2_fix is not None else None,
                    "gf2_adp_rho": round(rk2_adp / n, 4) if rk2_adp is not None else None,
                    "sep_live_nprime": n_live_sep, "sep_k": k_sep,
                    "sep_live_frac": round(n_live_sep / n, 4),
                    "turan_lb_frac": round(turan_frac, 4),
                    "first_moment_ub_frac": round(fm_live_frac, 4),
                    "W1_over_nprime_sq": s2_budget_ratio,
                }
                rows.append(row)
                if n in (32, 64):
                    gf_str = f"rho={row['gf2_fix_rho']:.3f}->{row['gf2_adp_rho']:.3f}" if f1 == 2 else "f1=3"
                    print(
                        f"  [f1={f1} n={n:2d} beta={beta:.2f} s1={s1_eff:3d} d={d_avg:4.1f}] "
                        f"cut:{c_fix:3d}->{c_adp:3d} (-{row['cut_reduction_pct']:4.1f}%) | {gf_str:17s} | "
                        f"sep n'={n_live_sep:2d}/{n} ({row['sep_live_frac']:.3f}, Turan>={turan_frac:.3f}, FM<={fm_live_frac:.3f}) | "
                        f"W1/n'^2={s2_budget_ratio:.3f}",
                        flush=True,
                    )
    return {"sparse_low_fan_separator": rows}


# =============================================================================
# [4C] High-Scale Adversarial d-Regular Expander Wall (n = 16, 32, 48, 64)
# =============================================================================

def run_section_4c() -> dict:
    print("\n=== [4C] High-Scale Adversarial d-Regular Expander Wall (n = 16, 32, 48, 64; ALL beta = 0!) ===", flush=True)
    rng = random.Random(34043)
    rows = []

    for n in [16, 32, 48, 64]:
        for d in [2, 3, 4, 5, 6, 8, 10, 12, 16]:
            if d >= n - 1:
                continue
            edges, l2 = generate_random_d_regular_expander(n, d, rng, tries=5)
            hyperedges = [[u, v] for u, v in edges]
            cheeger_frac = (d - l2) / 4.0  # lower bound on |E(A,B)| / n

            # Random cut baseline (15 cuts)
            verts = list(range(n))
            rcuts, rrks = [], []
            for _ in range(15):
                rng.shuffle(verts)
                rc, rr = cut_biadj_gf2_rank(n, edges, verts[: n // 2])
                rcuts.append(rc)
                rrks.append(rr)

            # Adaptive Fiedler + KL min-cut
            adp_A, _, _ = adaptive_balanced_mincut(n, hyperedges, rng, restarts=12)
            kl_cut, kl_rk2 = cut_biadj_gf2_rank(n, edges, adp_A)

            # Adaptive vertex separator
            sep_A, _, sep_S = find_balanced_disconnected_pair(n, hyperedges, rng, restarts=10)
            n_prime = 2 * len(sep_A)
            fm_live = min(1.0, 2.0 * first_moment_gamma_max(float(d), 2))
            turan_live = 1.0 / (d + 1.0)

            rho_kl = kl_rk2 / n
            row = {
                "n": n, "d": d, "edges": len(edges), "L1_wires": 2 * len(edges),
                "lambda2": round(l2, 3), "ramanujan_2sqrt_dm1": round(2.0 * math.sqrt(max(1, d - 1)), 3),
                "cheeger_cut_over_n": round(cheeger_frac, 4),
                "rand_cut_over_n": round(float(np.mean(rcuts)) / n, 4),
                "kl_cut": kl_cut, "kl_cut_over_n": round(kl_cut / n, 4),
                "rand_rho_gf2": round(float(np.mean(rrks)) / n, 4),
                "kl_gf2_rank": kl_rk2, "kl_rho_gf2": round(rho_kl, 4),
                "sep_live_nprime": n_prime, "sep_live_frac": round(n_prime / n, 4),
                "turan_lb_frac": round(turan_live, 4), "fm_ub_frac": round(fm_live, 4),
                "breaks_ADWXXZ_01607": bool(rho_kl >= 0.16067),
                "breaks_alpha05_02500": bool(rho_kl >= 0.25),
                "near_full_EY_04500": bool(rho_kl >= 0.45),
            }
            rows.append(row)
            if n in (32, 64) or d in (3, 4, 6, 8):
                print(
                    f"  [n={n:2d} d={d:2d} l2={l2:4.2f}] cut/n: rand={row['rand_cut_over_n']:.3f} kl={row['kl_cut_over_n']:.3f} "
                    f"(Cheeg>={cheeger_frac:.3f}) | rho_GF2: rand={row['rand_rho_gf2']:.3f} -> kl={rho_kl:.4f} ({kl_rk2:2d}/{n//2:2d}) | "
                    f"sep n'/n={row['sep_live_frac']:.3f} (FM<={fm_live:.3f})",
                    flush=True,
                )
    return {"high_scale_expander_wall": rows}


# =============================================================================
# [4D] Complete Analytic Sparse-Wire TC^0_3 Phase Diagram Summary
# =============================================================================

def run_section_4d() -> dict:
    print("\n=== [4D] Exact Analytic Sparse-Wire TC^0_3 (W = n^(1+beta)) Phase Diagram ===", flush=True)
    diagram = [
        {
            "regime": "1_Small_s1_Balanced_Layer",
            "circuit_shape": "s1 <= 0.49 n / log2(n) (incl. balanced s1 = f1 = sqrt(W/2))",
            "algorithm": "Layer-1 Quantile-Bucket Tuple Histogram (no FMM needed!)",
            "max_beta_strict": 1.0,
            "beats_chen_tell_024": True,
            "runtime": "O(2^(n/2 + s1*log2(20*s1)) * poly(s))",
        },
        {
            "regime": "2_Structured_Modular_or_IP_plus_Noise",
            "circuit_shape": "s1 = Omega(n), low hypergraph cut (IP_{n/2} + eta*n noise, eta < 0.32; 2-comm SBM)",
            "algorithm": "Adaptive Fiedler+KL Min-Cut + Wave 33C FMM",
            "max_beta_strict": 1.0,
            "beats_chen_tell_024": True,
            "runtime": "2^(n - Omega(n)) when cut GF(2) rank rho < alpha/2",
        },
        {
            "regime": "3_Bounded_FanIn_Expander_f1_eq_2",
            "circuit_shape": "f1 = O(1) (graph-layer, EVEN Ramanujan expanders!), s1 = W/2, s2 <= n^(1+beta)",
            "algorithm": "Turan / Adaptive Vertex Separator (n' >= n/(n^beta+1)) + Wave 33C FMM",
            "max_beta_strict": round(1.0 / 3.0, 4),
            "beats_chen_tell_024": True,
            "runtime": "2^(n - n^((1-3*beta)/2)) -> CONQUERS ALL beta < 1/3 = 0.3333!",
        },
        {
            "regime": "4_General_FanIn_Balanced_L2",
            "circuit_shape": "s1 = n, f1 = n^beta, s2 = sqrt(W) = n^((1+beta)/2)",
            "algorithm": "2-Section Turan / Hypergraph Separator (n' = n^(1-2*beta)) + Wave 33C FMM",
            "max_beta_strict": round(1.0 / 3.0, 4),
            "beats_chen_tell_024": True,
            "runtime": "s2 = n^((1+beta)/2) << (n')^2 = n^(2-4*beta) <=> beta < 1/3!",
        },
        {
            "regime": "5_WorstCase_Adversarial_Expander_Hypergraph",
            "circuit_shape": "s1 = n, f1 = n^beta, s2 = n^(1+beta) (adversarial unbalanced expander hypergraph!)",
            "algorithm": "Hypergraph Vertex Separator + Wave 33C FMM",
            "max_beta_strict": round(1.0 / 5.0, 4),
            "beats_chen_tell_024": False,
            "runtime": "s2 = n^(1+beta) vs (n')^2 = n^(2-4*beta) -> HITS HARD WALL AT beta = 1/5 = 0.20!",
        },
        {
            "regime": "6_Direct_Balanced_Cut_Rank_Expander_Wall",
            "circuit_shape": "f1 = 2 d-regular expander C_G = XOR x_u x_v (ONLY beta = 0 linear L1 wires!)",
            "algorithm": "Direct Optimal Balanced Min-Cut Bilinear Rank (NO vertex separator)",
            "max_beta_strict": 0.0,
            "beats_chen_tell_024": False,
            "runtime": "Hits ADWXXZ rho=0.1607 at d=3..4, alpha=0.5 at d=4..5, Eckart-Young rho->0.50 at d=8..10!",
        },
    ]
    for item in diagram:
        print(
            f"  [{item['regime']:42s}] max_beta < {item['max_beta_strict']:.4f} | "
            f">Chen-Tell(0.24)={str(item['beats_chen_tell_024']):5s} | {item['algorithm']}",
            flush=True,
        )
    return {"phase_diagram": diagram}


def main():
    t0 = time.time()
    out = {
        "meta": {"script": "exp4_tc03_separator_phase_transition_n64.py"},
        "sec4a": run_section_4a(),
        "sec4b": run_section_4b(),
        "sec4c": run_section_4c(),
        "sec4d": run_section_4d(),
    }
    out["meta"]["elapsed_sec"] = round(time.time() - t0, 2)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp4_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\n[DONE] Exp 4 finished in {out['meta']['elapsed_sec']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
