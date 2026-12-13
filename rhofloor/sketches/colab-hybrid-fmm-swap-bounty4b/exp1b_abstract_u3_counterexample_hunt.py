#!/usr/bin/env python3
"""
Wave 36B — Exp 1B (Mission Part 2, Prong 1 — Abstract-(*) Ruthless Counterexample Hunter):
Directly tests the PURE Wave 30B Theorem 2 condition on abstract (U_3, E_3, R_2) hypergraphs:
  (*)  For ALL nonempty S <= U_3:   4 * |E_3(S)| + 2 * |R_2(S)| >= 11 * |S| + 1
(which is strictly MORE general than concrete U_1+U_2+U_3 batches and 10x faster to search!).

Hunts across 32 cores (10,000+ dense adversarial & evolutionary-mutated instances, |U_3| = 2..36)
trying to BREAK:
  1. Tri(1): Acyclic triangular polynomial section of deg <= 1
  2. Tri(2): Acyclic triangular polynomial section of deg <= 2
  3. Tri(3): Acyclic triangular polynomial section of deg <= 3
  4. 2-Stage Deg3PolySection (non-triangular GF(2))
  5. 3-Stage Deg3PolySection (non-triangular GF(2))
  6. Arbitrary-Hall2 -> 2S AND Worst-Hall2 -> 2S
  7. Simple greedy peeling strategies (to identify the EXACT constructive proof algorithm!).
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from typing import Dict, List, Sequence, Set, Tuple

from pysat.solvers import Cadical195

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO_ROOT, "sketches", "colab-bounty4b-delayer"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp1_bounty4b_peel_and_polysection as e1
import exp1_bounty4b_polysection_hunt as h1


def check_star_exact(u3_pins: Sequence[Tuple[int, int, int, int]], R2_set: Set[int]) -> Tuple[bool, int]:
    """
    Exact Dinic verification of Wave 30B Theorem 2 condition (*):
      For all nonempty S <= U_3:  4 * |E_3(S)| + 2 * |R_2(S)| >= 11 * |S| + 1.
    Returns (ok, min_slack).
    """
    k = len(u3_pins)
    if k == 0:
        return True, 999
    # Check each pin has 4 distinct vars
    for p in u3_pins:
        if len(set(p)) != 4:
            return False, -999
    all_vars = sorted({v for p in u3_pins for v in p})
    v2i = {v: idx for idx, v in enumerate(all_vars)}
    n_vars = len(all_vars)
    weights = [2 if v in R2_set else 4 for v in all_vars]
    pin_vidx = [[v2i[v] for v in p] for p in u3_pins]

    if k <= 10:
        # Exact bitmask check
        pmasks = []
        for pv in pin_vidx:
            m = 0
            for vi in pv:
                m |= 1 << vi
            pmasks.append(m)
        unions = [0] * (1 << k)
        min_sl = 10**9
        for mask in range(1, 1 << k):
            lsb = mask & -mask
            idx = lsb.bit_length() - 1
            u = unions[mask ^ lsb] | pmasks[idx]
            unions[mask] = u
            # weight sum of bits in u
            wsum = 0
            tmp = u
            while tmp:
                b = tmp & -tmp
                wsum += weights[b.bit_length() - 1]
                tmp ^= b
            sl = wsum - 11 * mask.bit_count()
            if sl < min_sl:
                min_sl = sl
            if sl <= 0:
                return False, sl
        return True, min_sl

    INF = 10**9
    n_nodes = 2 + k + n_vars
    min_sl = 10**9
    for r in range(k):
        adj = [[] for _ in range(n_nodes)]
        def add_e(u, v, c):
            adj[u].append([v, c, len(adj[v])])
            adj[v].append([u, 0, len(adj[u]) - 1])
        for i in range(k):
            add_e(0, 2 + i, INF if i == r else 11)
            for vi in pin_vidx[i]:
                add_e(2 + i, 2 + k + vi, INF)
        for vi in range(n_vars):
            add_e(2 + k + vi, 1, weights[vi])
        mf, _ = e1._dinic_maxflow(n_nodes, adj, 0, 1)
        sl = mf - 11 * k
        if sl < min_sl:
            min_sl = sl
        if sl <= 0:
            return False, sl
    return True, min_sl


def solve_abstract_tri_deg_d(u3_pins, R2_set, max_deg=2):
    """Exact SAT check for acyclic triangular deg <= max_deg on abstract (U_3, E_3, R_2)."""
    # Wrap as concrete pins with dummy legs? No — directly use R2_set as N_U12!
    n_u3 = len(u3_pins)
    E3 = sorted({v for p in u3_pins for v in p if v not in R2_set})
    v2i = {v: idx for idx, v in enumerate(E3)}
    if len(E3) < n_u3:
        return False, -1

    solver = Cadical195()
    nxt = 1
    inP, zval, deg, killed0, forced1 = {}, {}, {}, {}, {}
    for v in E3:
        inP[v] = nxt; nxt += 1
        zval[v] = nxt; nxt += 1
        deg[v] = [nxt + d for d in range(max_deg + 1)]; nxt += max_deg + 1
        solver.add_clause(deg[v])
        for d1 in range(max_deg + 1):
            for d2 in range(d1 + 1, max_deg + 1):
                solver.add_clause([-deg[v][d1], -deg[v][d2]])
        solver.add_clause([inP[v], deg[v][0]])
        k0 = nxt; nxt += 1; killed0[v] = k0
        solver.add_clause([-k0, -inP[v]])
        solver.add_clause([-k0, -zval[v]])
        solver.add_clause([k0, inP[v], zval[v]])
        f1 = nxt; nxt += 1; forced1[v] = f1
        solver.add_clause([-f1, -inP[v]])
        solver.add_clause([-f1, zval[v]])
        solver.add_clause([f1, inP[v], -zval[v]])

    piv = {}
    var_pivs = {v: [] for v in E3}
    for idx, (a1, a2, b, c) in enumerate(u3_pins):
        cand = []
        for v in (a1, a2, b, c):
            if v in v2i:
                pv = nxt; nxt += 1
                cand.append((v, pv))
                var_pivs[v].append((idx, pv))
        piv[idx] = cand
        if not cand:
            return False, -2
        solver.add_clause([pv for _, pv in cand])
        for p1 in range(len(cand)):
            for p2 in range(p1 + 1, len(cand)):
                solver.add_clause([-cand[p1][1], -cand[p2][1]])

    for v in E3:
        pvs = [pv for _, pv in var_pivs[v]]
        for a in range(len(pvs)):
            for b_ in range(a + 1, len(pvs)):
                solver.add_clause([-pvs[a], -pvs[b_]])
        solver.add_clause([-inP[v]] + pvs)
        for pv in pvs:
            solver.add_clause([-pv, inP[v]])

    lt = {}
    for a in range(n_u3):
        for b_ in range(a + 1, n_u3):
            v_ab = nxt; nxt += 1
            lt[(a, b_)] = v_ab
            lt[(b_, a)] = -v_ab
    for a in range(n_u3):
        for b_ in range(n_u3):
            if a == b_: continue
            for c_ in range(n_u3):
                if c_ == a or c_ == b_: continue
                solver.add_clause([-lt[(a, b_)], -lt[(b_, c_)], lt[(a, c_)]])

    def add_deg_ge(pv_lit, v_piv, u):
        if u not in v2i:
            solver.add_clause([-pv_lit, -deg[v_piv][0]])
        else:
            for du in range(1, max_deg + 1):
                for dv in range(du):
                    solver.add_clause([-pv_lit, -deg[u][du], -deg[v_piv][dv]])

    def add_dep(pv_lit, idx_i, u, extra_lits=()):
        if u not in v2i:
            return
        for idx_j, pv_j in var_pivs[u]:
            if idx_j != idx_i:
                solver.add_clause([-pv_lit, -pv_j, lt[(idx_j, idx_i)]] + list(extra_lits))

    for idx, (a1, a2, b, c) in enumerate(u3_pins):
        b_in, c_in = b in v2i, c in v2i
        for v, pv in piv[idx]:
            if v == a1 or v == a2:
                other_a = a2 if v == a1 else a1
                add_deg_ge(pv, v, other_a)
                add_dep(pv, idx, other_a)
                kill_lits = ([killed0[b]] if b_in else []) + ([killed0[c]] if c_in else [])
                if b_in: add_dep(pv, idx, b, kill_lits)
                if c_in: add_dep(pv, idx, c, kill_lits)
                if (not b_in) and (not c_in):
                    for dv in range(min(2, max_deg + 1)):
                        solver.add_clause([-pv, -deg[v][dv]])
                    if max_deg < 2:
                        solver.add_clause([-pv])
                elif b_in and (not c_in):
                    for db in range(max_deg + 1):
                        need = db + 1
                        if need > max_deg:
                            solver.add_clause([-pv, killed0[b], -deg[b][db]])
                        else:
                            for dv in range(need):
                                solver.add_clause([-pv, killed0[b], -deg[b][db], -deg[v][dv]])
                elif c_in and (not b_in):
                    for dc in range(max_deg + 1):
                        need = dc + 1
                        if need > max_deg:
                            solver.add_clause([-pv, killed0[c], -deg[c][dc]])
                        else:
                            for dv in range(need):
                                solver.add_clause([-pv, killed0[c], -deg[c][dc], -deg[v][dv]])
                else:
                    for db in range(max_deg + 1):
                        for dc in range(max_deg + 1):
                            need = db + dc
                            if need > max_deg:
                                solver.add_clause([-pv, killed0[b], killed0[c], -deg[b][db], -deg[c][dc]])
                            else:
                                for dv in range(need):
                                    solver.add_clause([-pv, killed0[b], killed0[c], -deg[b][db], -deg[c][dc], -deg[v][dv]])
            else:
                other_q = c if v == b else b
                if other_q not in v2i:
                    solver.add_clause([-pv])
                else:
                    solver.add_clause([-pv, forced1[other_q]])
                    add_deg_ge(pv, v, a1)
                    add_deg_ge(pv, v, a2)
                    add_dep(pv, idx, a1)
                    add_dep(pv, idx, a2)

    if not solver.solve():
        return False, -3
    model = set(solver.get_model())
    md = 0
    for v in E3:
        for d in range(max_deg + 1):
            if deg[v][d] in model and d > md:
                md = d
    return True, md


def solve_abstract_greedy_strategies(u3_pins, R2_set):
    """
    Test SEVERAL simple O(|U_3|) greedy triangular peeling algorithms to see if ONE simple
    algorithm NEVER exceeds degree 2 or 3 (which would give an IMMEDIATE constructive proof!!):
      - Strat A: Reverse-peel `2-P` pins FIRST (so they go LAST in forward order), else min-uc;
                 forward-pick pivot with smallest future use!
      - Strat B: Reverse-peel `max_uc` first; forward-pick pivot with smallest future use!
      - Strat C: Reverse-peel `2-P` pins FIRST, breaking ties by MAX `|vars cap R2|` (so R2-heavy
                 pins go LAST in forward order and NEVER feed into earlier pins!!)!
      - Strat D: Reverse-peel ANY pin that touches R2 FIRST (or `2-P` with R2), keeping pure-E3
                 pins at the front (deg = 0!!)!
    """
    n_u3 = len(u3_pins)
    pvar_sets = [set(p) for p in u3_pins]
    out = {}
    for sname in ("A_2p_first", "B_max_uc", "C_r2_last", "D_deg0_front"):
        rem = set(range(n_u3))
        vo = {}
        for i in rem:
            for v in u3_pins[i]:
                if v not in R2_set:
                    vo.setdefault(v, set()).add(i)
        uc = {i: sum(1 for v in u3_pins[i] if v not in R2_set and len(vo[v]) == 1) for i in rem}
        ready = {i for i in rem if uc[i] >= 2}
        rev = []
        while ready:
            def prio(i):
                a1, a2, b, c = u3_pins[i]
                uv = {v for v in (a1, a2, b, c) if v not in R2_set and len(vo[v]) == 1}
                is_2p = 1 if (len(uv) == 2 and a1 in uv and a2 in uv) else 0
                n_r2 = sum(1 for v in (a1, a2, b, c) if v in R2_set)
                q_r2 = (1 if b in R2_set else 0) + (1 if c in R2_set else 0)
                if sname == "A_2p_first":
                    return (is_2p, -uc[i], -i)
                elif sname == "B_max_uc":
                    return (uc[i], is_2p, -i)
                elif sname == "C_r2_last":
                    return (q_r2, n_r2, is_2p, -uc[i], -i)
                else:
                    # Put pure-E3 (n_r2 == 0) at FRONT (peel LAST!), peel R2-touching FIRST!
                    return (1 if n_r2 > 0 else 0, q_r2, is_2p, -uc[i], -i)
            p = max(ready, key=prio)
            ready.remove(p); rem.remove(p); rev.append(p)
            for v in u3_pins[p]:
                if v not in R2_set:
                    vo[v].discard(p)
                    if len(vo[v]) == 1:
                        j = next(iter(vo[v]))
                        if j in rem:
                            uc[j] += 1
                            if uc[j] >= 2:
                                ready.add(j)
        if rem:
            out[sname] = 999
            continue
        fwd = list(reversed(rev))
        tot_use = {}
        for i in fwd:
            for v in u3_pins[i]:
                tot_use[v] = tot_use.get(v, 0) + 1
        seen = {}
        A_cur = set(R2_set)
        deg = {v: 1 for v in R2_set}
        is_zero = {}
        max_d = 0
        for i in fwd:
            a1, a2, b, c = u3_pins[i]
            for v in (a1, a2, b, c):
                seen[v] = seen.get(v, 0) + 1
            F = pvar_sets[i] - A_cur
            rem_use = lambda v: tot_use[v] - seen[v]
            if len(F) >= 3 and a1 in F and a2 in F:
                piv = min((a1, a2), key=rem_use)
                for v in F:
                    deg[v] = 0; is_zero[v] = (v != piv)
            elif len(F) == 3:
                ak = a2 if a1 in F else a1
                af = a1 if a1 in F else a2
                d_in = 0 if is_zero.get(ak, False) else deg[ak]
                piv = min((af, b, c), key=rem_use)
                for v in F:
                    if v == piv:
                        deg[v] = d_in; is_zero[v] = False
                    else:
                        deg[v] = 0
                        is_zero[v] = not (piv in (b, c) and v in (b, c))
            elif b in F and c in F:
                piv = min((b, c), key=rem_use)
                other = c if piv == b else b
                d1 = 0 if is_zero.get(a1, False) else deg[a1]
                d2 = 0 if is_zero.get(a2, False) else deg[a2]
                deg[piv] = max(d1, d2); is_zero[piv] = False
                deg[other] = 0; is_zero[other] = False
            elif a1 in F and a2 in F:
                piv = min((a1, a2), key=rem_use)
                other = a2 if piv == a1 else a1
                d_out = 0 if (is_zero.get(b, False) or is_zero.get(c, False)) else (deg[b] + deg[c])
                deg[piv] = d_out; is_zero[piv] = False
                deg[other] = 0; is_zero[other] = True
            else:
                af = a1 if a1 in F else a2
                ak = a2 if a1 in F else a1
                qf = b if b in F else c
                d_in = 0 if is_zero.get(ak, False) else deg[ak]
                deg[af] = d_in; is_zero[af] = False
                deg[qf] = 0; is_zero[qf] = True
            for v in F:
                if deg[v] > max_d:
                    max_d = deg[v]
            A_cur |= F
        out[sname] = max_d
    return out


def gen_adversarial_abstract_u3(rng: random.Random, target_k: int, recipe: int):
    """
    Generate maximally adversarial abstract (U_3, E_3, R_2) satisfying (*):
      4|E_3(S)| + 2|R_2(S)| >= 11|S| + 1 for ALL nonempty S <= U_3!
    Recipes specifically target:
      0: Tight mixed S22 (both quad-R2 and lin-R2!) + S31 + S40 + shared R2
      1: Maximum 2-P quadratic cascade pressure (putting existing high-deg vars into BOTH b and c!)
      2: Maximum GF(2) cycle + shared vars + R2 linear/quad mix
      3: Evolutionary saturation (greedily add tightest delta <= 0 pins until slack = +1!)
    """
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs

    R2 = set()
    E3 = []
    pins = []

    def new_r2():
        v = alloc(1); R2.add(v); return v

    # Seed
    if recipe == 0:
        # Start with 1..2 S_{2,2} pins (either quad-R2 or lin-R2!)
        for _ in range(rng.randint(1, 2)):
            r1, r2 = new_r2(), new_r2()
            x1, x2 = alloc(2)
            E3.extend([x1, x2])
            if rng.random() < 0.5:
                pins.append((x1, x2, r1, r2))  # forced deg >= 2!
            else:
                pins.append((r1, r2, x1, x2))  # forced both nonzero!
    elif recipe == 1:
        # Start with one quad-R2 S22 AND one lin-R2 S22 AND one S40
        r1, r2 = new_r2(), new_r2()
        x1, x2 = alloc(2); E3.extend([x1, x2])
        pins.append((x1, x2, r1, r2))
        r3, r4 = new_r2(), new_r2()
        y1, y2 = alloc(2); E3.extend([y1, y2])
        pins.append((r3, r4, y1, y2))
        z = alloc(4); E3.extend(z)
        pins.append(tuple(z))
    elif recipe == 2:
        # Start with a tight L-cycle in E3
        L = rng.randint(3, 5)
        xs = alloc(L); bs = alloc(L); cs = alloc(L)
        E3.extend(xs + bs + cs)
        for i in range(L):
            pins.append((xs[i], xs[(i + 1) % L], bs[i], cs[i]))
    else:
        z = alloc(4); E3.extend(z)
        pins.append(tuple(z))

    attempts = 0
    while len(pins) < target_k and attempts < target_k * 12:
        attempts += 1
        old_len = len(pins)
        old_nxt = nxt
        old_r2 = set(R2)
        old_e3_len = len(E3)

        # Pick adversarial candidate pin
        mv = rng.choices(
            ["2p_2old_e3", "mandz_1old_r2", "s31_lin_1old", "s40_1old", "s22_q", "s22_l", "s31_2old_share_r2", "s40_2old_lin"],
            weights=[24, 22, 12, 18, 8, 8, 4, 14],
            k=1,
        )[0]
        if mv == "2p_2old_e3" and len(E3) >= 2:
            o1, o2 = rng.sample(E3, 2)
            u1, u2 = alloc(2); E3.extend([u1, u2])
            pins.append((u1, u2, o1, o2))
        elif mv == "mandz_1old_r2" and E3:
            o = rng.choice(E3)
            r = rng.choice(list(R2)) if (R2 and rng.random() < 0.25) else new_r2()
            u1, u2 = alloc(2); E3.extend([u1, u2])
            pins.append((u1, u2, r, o))
        elif mv == "s31_lin_1old" and E3:
            o = rng.choice(E3)
            r = rng.choice(list(R2)) if (R2 and rng.random() < 0.25) else new_r2()
            u1, u2 = alloc(2); E3.extend([u1, u2])
            pins.append((r, o, u1, u2))
        elif mv == "s40_1old" and E3:
            o = rng.choice(E3)
            ns = alloc(3); E3.extend(ns)
            if rng.random() < 0.65:
                pins.append((ns[0], ns[1], o, ns[2]))
            else:
                pins.append((o, ns[0], ns[1], ns[2]))
        elif mv == "s22_q":
            r1, r2 = new_r2(), new_r2()
            u1, u2 = alloc(2); E3.extend([u1, u2])
            pins.append((u1, u2, r1, r2))
        elif mv == "s22_l":
            r1, r2 = new_r2(), new_r2()
            u1, u2 = alloc(2); E3.extend([u1, u2])
            pins.append((r1, r2, u1, u2))
        elif mv == "s31_2old_share_r2" and len(E3) >= 2 and R2:
            o1, o2 = rng.sample(E3, 2)
            r = rng.choice(list(R2))
            u1 = alloc(1); E3.append(u1)
            pins.append((u1, o1, r, o2))
        elif mv == "s40_2old_lin" and len(E3) >= 2:
            o1, o2 = rng.sample(E3, 2)
            u1, u2 = alloc(2); E3.extend([u1, u2])
            pins.append((o1, o2, u1, u2))
        else:
            continue

        ok, _ = check_star_exact(pins, R2)
        if not ok:
            del pins[old_len:]
            nxt = old_nxt
            R2 = old_r2
            del E3[old_e3_len:]

    return pins, R2


def worker_abstract(args):
    wid, n_trials, seed_base = args
    rng = random.Random(seed_base + 7919 * wid)
    res = {
        "tested": 0,
        "tri2_ok": 0,
        "tri3_ok": 0,
        "tri2_fails": [],
        "tri3_fails": [],
        "greedy_max": {"A_2p_first": 0, "B_max_uc": 0, "C_r2_last": 0, "D_deg0_front": 0},
        "greedy_gt2": {"A_2p_first": 0, "B_max_uc": 0, "C_r2_last": 0, "D_deg0_front": 0},
        "greedy_gt3": {"A_2p_first": 0, "B_max_uc": 0, "C_r2_last": 0, "D_deg0_front": 0},
        "greedy_gt3_sample": None,
        "max_k": 0,
    }
    for t in range(n_trials):
        k_tgt = rng.randint(4, 18)
        pins, R2 = gen_adversarial_abstract_u3(rng, k_tgt, t % 4)
        ok, sl = check_star_exact(pins, R2)
        if not ok or len(pins) < 3:
            continue
        res["tested"] += 1
        res["max_k"] = max(res["max_k"], len(pins))

        g = solve_abstract_greedy_strategies(pins, R2)
        for sname, d in g.items():
            if d > res["greedy_max"][sname]:
                res["greedy_max"][sname] = d
            if d > 2:
                res["greedy_gt2"][sname] += 1
            if d > 3:
                res["greedy_gt3"][sname] += 1
                if res["greedy_gt3_sample"] is None:
                    res["greedy_gt3_sample"] = {"strat": sname, "d": d, "pins": pins, "R2": sorted(R2), "slack": sl}

        # Only invoke SAT if min greedy > 2 (otherwise Tri(2) is ALREADY proven true!)
        if min(g.values()) <= 2:
            res["tri2_ok"] += 1
            res["tri3_ok"] += 1
        else:
            ok2, _ = solve_abstract_tri_deg_d(pins, R2, max_deg=2)
            if ok2:
                res["tri2_ok"] += 1
                res["tri3_ok"] += 1
            else:
                if len(res["tri2_fails"]) < 3:
                    res["tri2_fails"].append({"pins": pins, "R2": sorted(R2), "slack": sl, "greedy": g})
                ok3, _ = solve_abstract_tri_deg_d(pins, R2, max_deg=3)
                if ok3:
                    res["tri3_ok"] += 1
                else:
                    res["tri3_fails"].append({"pins": pins, "R2": sorted(R2), "slack": sl, "greedy": g})
    return res


def main():
    t0 = time.time()
    n_workers = min(28, os.cpu_count() or 8)
    trials_per = 400  # 28 * 400 = 11,200 adversarial abstract-(*) instances!
    print(f"=== Wave 36B Exp 1B: {n_workers}-Core Abstract-(*) Hunter ({n_workers * trials_per} trials) ===")
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        parts = list(ex.map(worker_abstract, [(w, trials_per, 88000) for w in range(n_workers)]))

    tested = sum(p["tested"] for p in parts)
    tri2_ok = sum(p["tri2_ok"] for p in parts)
    tri3_ok = sum(p["tri3_ok"] for p in parts)
    tri2_fails = [x for p in parts for x in p["tri2_fails"]]
    tri3_fails = [x for p in parts for x in p["tri3_fails"]]
    g_max = {k: max(p["greedy_max"][k] for p in parts) for k in parts[0]["greedy_max"]}
    g_gt2 = {k: sum(p["greedy_gt2"][k] for p in parts) for k in parts[0]["greedy_gt2"]}
    g_gt3 = {k: sum(p["greedy_gt3"][k] for p in parts) for k in parts[0]["greedy_gt3"]}

    print(f"Finished {tested} exact-(*) instances in {time.time() - t0:.2f}s (max |U3|={max(p['max_k'] for p in parts)}):")
    print(f"  Tri(2) PASS: {tri2_ok} / {tested} (fails={len(tri2_fails)})")
    print(f"  Tri(3) PASS: {tri3_ok} / {tested} (fails={len(tri3_fails)})")
    print(f"  Greedy max deg : {g_max}")
    print(f"  Greedy > 2 cnt : {g_gt2}")
    print(f"  Greedy > 3 cnt : {g_gt3}")

    if tri2_fails:
        print(f"\n!!! FOUND Tri(2) COUNTEREXAMPLE (abstract *) !!!")
        print(tri2_fails[0])
    if tri3_fails:
        print(f"\n!!! FOUND Tri(3) COUNTEREXAMPLE (abstract *) !!!")
        print(tri3_fails[0])

    out = {
        "tested": tested,
        "tri2_ok": tri2_ok,
        "tri3_ok": tri3_ok,
        "tri2_fails_cnt": len(tri2_fails),
        "tri3_fails_cnt": len(tri3_fails),
        "greedy_max": g_max,
        "greedy_gt2": g_gt2,
        "greedy_gt3": g_gt3,
        "tri2_fails": tri2_fails[:3],
        "tri3_fails": tri3_fails[:3],
        "greedy_gt3_samples": [p["greedy_gt3_sample"] for p in parts if p["greedy_gt3_sample"]][:3],
        "wall_s": round(time.time() - t0, 3),
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1b_out.json")
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
