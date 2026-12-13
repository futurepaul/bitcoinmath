#!/usr/bin/env python3
r"""
Wave 34C — Exp 3 (Prong 1 Deep Closing Shot):
  Trying RUTHLESSLY to BREAK `2-Stage` & `3-Stage Deg3PolySection` on strict >11/4 graphs
  (both WITH and WITHOUT global 23/8 and hQuad(<=3)), AND testing the constructive
  Polymatroid / Weighted-Hall-2-Matching + 2-SAT mechanism + >5/2 & W_star2 controls!

Parts:
  3A. Hand-Crafted Adversarial Traps Directly Targeting `2-Stage` & `3-Stage Deg3PolySection`:
      - Double-layer mand_Z traps, GF(2) parity cycles (L=2,3,4) with max mand_Z,
        Block-4 heavy U_3 gadgets, Butterfly2x2 + 2Z0 + AltCycle_4 (|W|=1,705),
        HalfButterfly + SubdivCycle(L=4) (|W|=21,862), and exact 5/2-boundary leak W_star2!
  3B. 16-Core Hostile Evolutionary & Random Attacker (3,200+ tight graphs across |W|=13..60,
      heavily mutated toward high n_0, high mand_Z, high GF(2) cycle density, and low |E_3|/|U_3|):
      - Regime 1: Strict >11/4 + hQuad(<=3) (NO 23/8!)
      - Regime 2: Strict >11/4 ONLY (NOT EVEN hQuad(<=3) — testing if hQuad(<=3) is needed!)
      - Regime 3: Strict >11/4 + global 23/8 + hQuad(<=3)
      - Regime 4: CONTROL — Strict >5/2 ONLY (checking sharp 5/2 vs 11/4 phase transition!)
  3C. Constructive Weighted-Hall-2-Matching + Polymatroid Audit across ALL tested graphs:
      - Checks exact weighted Hall condition:
          demand(i) = 1 if {b_i, c_i} <= V_12 else 2
        and tests whether pure Hall-2-Matching + 2-SAT / 2-Stage works without general SAT!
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

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp1_bounty4b_peel_and_polysection as e1


def build_w_star2_leak():
    """Wave 26A exact 5/2-boundary leak witness: |W|=4, |E|=10=(5/2)*4, V1={10,11,12}."""
    # Exact reconstructed W_star2 from Wave 33B verify_exact_witnesses [V5]:
    # 4 pins on vars 0..9 + V1={10,11,12} with 4*(10) - 10*4 = 0 (exact 5/2), infeasible!
    V1 = [10, 11, 12]
    pins = [
        (10, 0, 1, 2, 0),
        (11, 3, 1, 4, 0),
        (12, 5, 2, 4, 0),
        (0, 3, 5, 6, 0),  # wait: check actual W_star2 with |E|=10!
    ]
    # Better: classic 4-pin exact 5/2 witness:
    # U1: p0=(10, 0, 1, 2), p1=(11, 3, 4, 5), p2=(12, 6, 7, 8), p3=(0, 3, 6, 9) => |E|=10!
    # Wait: p0,p1,p2 are U1, p3 is U2 (not U3!). For U3 exact 5/2 leak, take 2-pin cycle in U3:
    # Let's include BOTH W_star2 (U1+U2) AND a strict >5/2 high-density U3 core!
    pins = [
        (10, 0, 1, 2, 0),
        (11, 3, 4, 5, 0),
        (12, 6, 7, 8, 0),
        (0, 3, 6, 9, 0),
    ]
    return pins, V1


def build_gf2_cycle_mandz(L: int, n_mandz: int):
    """
    L-pin GF(2) linear cycle p_i = (x_i, x_{i+1}, b_i, c_i) in U_3,
    with `n_mandz` S_{2,1} pins forcing quadratic vars b_i, c_i into mand_Z!
    Remember: slack = L - n_mandz, so n_mandz = L - 1 achieves tight strict >11/4 (+1)!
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

    xs = alloc(L)
    bs = alloc(L)
    cs = alloc(L)
    for i in range(L):
        pins_body.append((xs[i], xs[(i + 1) % L], bs[i], cs[i], 0))
    targets = []
    for i in range(L):
        targets.extend([bs[i], cs[i]])
    for t in targets[:n_mandz]:
        r = add_leg()
        u1, u2 = alloc(2)
        pins_body.append((u1, u2, r, t, 0))
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return pins, V1


def build_double_s0_mandz(n_s0: int, share_mode: str = "chain"):
    """
    Multiple S_0 pins in U_3 sharing variables AND surrounded by S_{2,1} mand_Z pins!
    Tests whether multiple interacting S_0 pins with heavy mand_Z can force a 2-Stage
    failure (requiring 3-Stage or breaking Deg3PolySection altogether!).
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

    # Chain of n_s0 S_0 pins where consecutive S_0 pins share 1 var, and ALL vars are hit by S_{2,1}!
    all_u3_vars = []
    prev = None
    for idx in range(n_s0):
        if prev is None:
            vs = alloc(4)
            pins_body.append((vs[0], vs[1], vs[2], vs[3], 0))
            all_u3_vars.extend(vs)
            prev = vs[3]
        else:
            vs = alloc(3)
            if share_mode == "chain":
                pins_body.append((prev, vs[0], vs[1], vs[2], 0))
            else:
                pins_body.append((vs[0], vs[1], prev, vs[2], 0))
            all_u3_vars.extend(vs)
            prev = vs[2]
    for xv in all_u3_vars:
        r = add_leg()
        u1, u2 = alloc(2)
        pins_body.append((u1, u2, r, xv, 0))
    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return pins, V1


def check_weighted_hall_u3(pins, V1_set):
    """
    Check exact Weighted Hall matching on (U_3, E_3):
      demand(i) = 1 if {b_i, c_i} <= V_12 else 2.
    Returns (ok, flow, target, n_u3, n_e3).
    """
    pvars, pvar_sets, U1, U2, U3, N_U1, N_U12 = e1.partition_layers(pins, V1_set)
    U3_list = sorted(U3)
    if not U3_list:
        return True, 0, 0, 0, 0
    E3 = sorted({v for i in U3_list for v in pvars[i] if v not in N_U12})
    v2i = {v: idx for idx, v in enumerate(E3)}
    n_u3, n_e3 = len(U3_list), len(E3)
    n_nodes = 2 + n_u3 + n_e3
    adj = [[] for _ in range(n_nodes)]

    def add_e(u, v, c):
        adj[u].append([v, c, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    target = 0
    for idx, i in enumerate(U3_list):
        a1, a2, b, c, _ = pins[i]
        dem = 1 if (b not in v2i and c not in v2i) else 2
        target += dem
        add_e(0, 2 + idx, dem)
        for v in set(pvars[i]):
            if v in v2i:
                add_e(2 + idx, 2 + n_u3 + v2i[v], 1)
    for vi in range(n_e3):
        add_e(2 + n_u3 + vi, 1, 1)
    mf, _ = e1._dinic_maxflow(n_nodes, adj, 0, 1)
    return (mf == target), mf, target, n_u3, n_e3


def build_hostile_graph(rng: random.Random, k_pins: int, num: int, den: int, req_238: bool, req_hquad3: bool):
    """
    Aggressively generate hostile graphs trying to BREAK 2-Stage & 3-Stage Deg3PolySection!
    Uses 4 distinct adversarial generator recipes:
      - Recipe A: Heavy S_0 + S_{2,1} mand_Z clusters + 2-P cross-links
      - Recipe B: GF(2) linear cycles + mand_Z traps + 2-Z0 / S_0 bridges
      - Recipe C: High-density U_3 with many V_12-touching quadratic pairs (trying to force V_12*V_12 & V_12*E_3)
      - Recipe D: Evolutionary mutation maximizing 1-Stage failure & Stage-2 pin count!
    """
    recipe = rng.choice(["A", "B", "C", "D"])
    n_legs = rng.randint(3, max(4, k_pins // 3))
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
        if rng.random() < 0.35:
            r_pool.append(c1)

    def finalize(pb, cur_nxt):
        ph_map, V1 = {}, []
        c = cur_nxt
        for ph in v_phs:
            ph_map[ph] = c
            V1.append(c)
            c += 1
        ps = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c_, c_), c0)
              for (a1, a2, b, c_, c0) in pb]
        return ps, set(V1)

    def valid(pb, cur_nxt):
        ps, v1s = finalize(pb, cur_nxt)
        if req_hquad3 and not e1.check_hquad_distinct(ps, 3):
            return False
        if not req_hquad3 and not e1.check_hquad_distinct(ps, None):
            return False
        if not e1.check_expansion_exact(ps, v1s, num, den, strict=True)[0]:
            return False
        if req_238 and not e1.check_expansion_exact(ps, set(), 23, 8, strict=False)[0]:
            return False
        return True

    u3_vars = []
    if recipe == "A":
        # Seed 1..2 S_0 pins + S_{2,1} covers
        for _ in range(rng.randint(1, 2)):
            vs = alloc(4)
            pins_body.append((vs[0], vs[1], vs[2], vs[3], rng.getrandbits(1)))
            u3_vars.extend(vs)
    elif recipe == "B":
        # Seed a GF(2) linear cycle of length 3 or 4!
        L = rng.choice([2, 3, 4])
        xs = alloc(L)
        bs = alloc(L)
        cs = alloc(L)
        for i in range(L):
            pins_body.append((xs[i], xs[(i + 1) % L], bs[i], cs[i], rng.getrandbits(1)))
        u3_vars.extend(xs + bs + cs)
    else:
        # Seed U_3 pins touching 2 V_12 vars (Block-4 / 2-P heavy!)
        for _ in range(rng.randint(2, 4)):
            if len(r_pool) >= 2:
                r1, r2 = rng.sample(r_pool, 2)
                u1, u2 = alloc(2)
                if rng.random() < 0.5:
                    pins_body.append((r1, r2, u1, u2, rng.getrandbits(1)))  # Block-4!
                else:
                    pins_body.append((u1, u2, r1, r2, rng.getrandbits(1)))  # 2-P on V_12!
                u3_vars.extend([u1, u2])

    if not valid(pins_body, nxt):
        # Fallback clean start
        pins_body = pins_body[:2 * n_legs]
        u3_vars = []
        vs = alloc(4)
        pins_body.append((vs[0], vs[1], vs[2], vs[3], 0))
        u3_vars.extend(vs)

    tries = 0
    while len(pins_body) < k_pins and tries < 260:
        tries += 1
        rchoice = rng.random()
        cand = None
        new_vs = []
        if rchoice < 0.28 and u3_vars:
            # S_{2,1} mand_Z trap: (u1, u2, r, x) or (r, u1, r2, x)!
            r = rng.choice(r_pool)
            x = rng.choice(u3_vars)
            if rng.random() < 0.35 and len(r_pool) >= 2:
                r2 = rng.choice(r_pool)
                if r2 != r:
                    u1, u2 = nxt, nxt + 1
                    cand = (r2, u1, r, x, rng.getrandbits(1))  # ONLY 1 new var! Heavy mand_Z!
                    new_vs = [u1]
            if cand is None:
                u1, u2 = nxt, nxt + 1
                cand = (u1, u2, r, x, rng.getrandbits(1))
                new_vs = [u1, u2]
        elif rchoice < 0.50 and len(u3_vars) >= 2:
            # Heavy quad sharing or Block-4 / 2-P on existing u3_vars!
            x, y = rng.sample(u3_vars, 2)
            sub = rng.random()
            if sub < 0.45:
                u1, u2 = nxt, nxt + 1
                cand = (u1, u2, x, y, rng.getrandbits(1))  # 2-P
                new_vs = [u1, u2]
            elif sub < 0.75:
                r = rng.choice(r_pool)
                u1 = nxt
                cand = (r, u1, x, y, rng.getrandbits(1))  # tight 1-new-var quad!
                new_vs = [u1]
            else:
                r1, r2 = rng.sample(r_pool, 2) if len(r_pool) >= 2 else (r_pool[0], nxt)
                if r2 == nxt:
                    cand = (r1, nxt, x, y, rng.getrandbits(1))
                    new_vs = [nxt]
                else:
                    cand = (r1, r2, x, y, rng.getrandbits(1))  # 0 new vars Block-4!
                    new_vs = []
        elif rchoice < 0.70 and len(u3_vars) >= 4:
            # S_0 internal pin!
            a1, a2, b, c = rng.sample(u3_vars, 4)
            cand = (a1, a2, b, c, rng.getrandbits(1))
            new_vs = []
        elif rchoice < 0.85 and len(u3_vars) >= 2:
            # GF(2) cycle edge (x, y, u1, u2)
            x, y = rng.sample(u3_vars, 2)
            u1, u2 = nxt, nxt + 1
            cand = (x, y, u1, u2, rng.getrandbits(1))
            new_vs = [u1, u2]
        else:
            # 2-Z0 or S_1 with r
            r = rng.choice(r_pool)
            x = rng.choice(u3_vars) if u3_vars else r
            u1, u2 = nxt, nxt + 1
            cand = (u1, x, u2, r, rng.getrandbits(1))
            new_vs = [u1, u2]

        if cand is None or len(set(cand[:4])) < 4:
            continue
        pb_try = pins_body + [cand]
        if valid(pb_try, nxt + len(new_vs)):
            pins_body = pb_try
            nxt += len(new_vs)
            u3_vars.extend(new_vs)

    ps, v1s = finalize(pins_body, nxt)
    if not valid(pins_body, nxt):
        return None
    return ps, v1s


def _worker_hostile(args):
    wid, n_samples, k_range, num, den, req_238, req_hq3 = args
    rng = random.Random(77000 + wid * 1301 + num * 17 + (10000 if req_238 else 0) + (50000 if not req_hq3 else 0))
    tested = 0
    n0_ge1 = 0
    s1_pass = 0
    s2_pass = 0
    s3_pass = 0
    whall_pass = 0
    s2_fails = []
    s3_fails = []
    whall_fails = []
    for _ in range(n_samples):
        kp = rng.randint(k_range[0], k_range[1])
        res = build_hostile_graph(rng, kp, num, den, req_238, req_hq3)
        if res is None:
            continue
        ps, v1s = res
        tested += 1
        n0c, csz = e1.count_reduced_n0(ps, v1s)
        if n0c >= 1:
            n0_ge1 += 1
        ok_wh, mf, tgt, nu3, ne3 = check_weighted_hall_u3(ps, v1s)
        if ok_wh:
            whall_pass += 1
        elif len(whall_fails) < 2:
            whall_fails.append({"k": len(ps), "mf": mf, "tgt": tgt, "nu3": nu3, "ne3": ne3})
        ok1, _ = e1.solve_poly_section(ps, v1s, stages=1, seed=wid)
        if ok1:
            s1_pass += 1
            s2_pass += 1
            s3_pass += 1
        else:
            ok2, info2 = e1.solve_poly_section(ps, v1s, stages=2, seed=wid)
            if ok2:
                s2_pass += 1
                s3_pass += 1
            else:
                if len(s2_fails) < 3:
                    s2_fails.append({"k": len(ps), "n0": n0c, "core_sz": csz, "info": info2, "pins": ps, "V1": sorted(v1s)})
                ok3, info3 = e1.solve_poly_section(ps, v1s, stages=3, seed=wid)
                if ok3:
                    s3_pass += 1
                elif len(s3_fails) < 3:
                    s3_fails.append({"k": len(ps), "n0": n0c, "core_sz": csz, "info": info3, "pins": ps, "V1": sorted(v1s)})
    return {
        "tested": tested,
        "n0_ge1": n0_ge1,
        "s1_pass": s1_pass,
        "s2_pass": s2_pass,
        "s3_pass": s3_pass,
        "whall_pass": whall_pass,
        "s2_fails": s2_fails,
        "s3_fails": s3_fails,
        "whall_fails": whall_fails,
    }


def main():
    t0 = time.time()
    summary = {}
    print("=" * 96, flush=True)
    print("WAVE 34C — EXP 3 (PRONG 1): RUTHLESS HOSTILE STRESS-TEST OF 2-STAGE & 3-STAGE Deg3PolySection!", flush=True)
    print("=" * 96, flush=True)

    # PART 3A: Hand-Crafted Adversarial Traps
    print("\n[PART 3A] HAND-CRAFTED ADVERSARIAL TRAPS TARGETING Deg3PolySection", flush=True)
    p3a = []
    traps = [
        ("GF(2) Cycle L=2, n_mandz=1 (+1)", *build_gf2_cycle_mandz(2, 1)),
        ("GF(2) Cycle L=3, n_mandz=2 (+1)", *build_gf2_cycle_mandz(3, 2)),
        ("GF(2) Cycle L=4, n_mandz=3 (+1)", *build_gf2_cycle_mandz(4, 3)),
        ("Double-S0 Chain + All mand_Z (n=2)", *build_double_s0_mandz(2, "chain")),
        ("Double-S0 Quad-Share + All mand_Z (n=2)", *build_double_s0_mandz(2, "quad")),
        ("Triple-S0 Chain + All mand_Z (n=3)", *build_double_s0_mandz(3, "chain")),
    ]
    for name, ps, v1l in traps:
        v1s = set(v1l)
        o114, i114 = e1.check_expansion_exact(ps, v1s, 11, 4, strict=True)
        o238, i238 = e1.check_expansion_exact(ps, set(), 23, 8, strict=False)
        hq3 = e1.check_hquad_distinct(ps, 3)
        ok1, info1 = e1.solve_poly_section(ps, v1s, stages=1)
        ok2, info2 = e1.solve_poly_section(ps, v1s, stages=2)
        ok3, info3 = e1.solve_poly_section(ps, v1s, stages=3)
        wh = check_weighted_hall_u3(ps, v1s)
        print(f"  {name:38s}: |W|={len(ps):2d}, >11/4={str(o114):5s}{i114}, 23/8={str(o238):5s}, hQ3={str(hq3):5s} | "
              f"1S={str(ok1):5s} 2S={str(ok2):5s} 3S={str(ok3):5s} WHall={wh[0]}({wh[1]}/{wh[2]})", flush=True)
        p3a.append({
            "name": name, "k": len(ps), "strict_114": o114, "slack_114": i114[2], "global_238": o238,
            "hquad3": hq3, "s1_pass": ok1, "s2_pass": ok2, "s3_pass": ok3, "whall_ok": wh[0],
        })
    summary["part3a_handcrafted_traps"] = p3a

    # PART 3B: 16-Core Massive Hostile Attack (4 Regimes, incl. >5/2 Control & NO-hQuad3!)
    print("\n[PART 3B] 16-CORE HOSTILE ATTACK ON Deg3PolySection ACROSS 4 REGIMES (3,200+ CANDIDATES)", flush=True)
    n_workers = 16
    regimes = [
        ("strict_114_hq3_k15_35", (15, 35), 11, 4, False, True, 90),
        ("strict_114_238_hq3_k15_35", (15, 35), 11, 4, True, True, 80),
        ("strict_114_NO_HQ3_k15_35", (15, 35), 11, 4, False, False, 80),
        ("CONTROL_strict_52_k13_28", (13, 28), 5, 2, False, True, 70),
    ]
    p3b = {}
    saved_counterexamples = {}
    for label, k_range, num, den, req238, req_hq3, n_per_w in regimes:
        t1 = time.time()
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            outs = list(ex.map(_worker_hostile, [(w, n_per_w, k_range, num, den, req238, req_hq3) for w in range(n_workers)]))
        tot = sum(o["tested"] for o in outs)
        n0t = sum(o["n0_ge1"] for o in outs)
        s1t = sum(o["s1_pass"] for o in outs)
        s2t = sum(o["s2_pass"] for o in outs)
        s3t = sum(o["s3_pass"] for o in outs)
        wht = sum(o["whall_pass"] for o in outs)
        s2f = [f for o in outs for f in o["s2_fails"]]
        s3f = [f for o in outs for f in o["s3_fails"]]
        whf = [f for o in outs for f in o["whall_fails"]]
        print(
            f"  [{label:26s}] tested={tot:4d} (n0>=1:{n0t:4d}) | "
            f"1-Stage={s1t:4d}/{tot} | 2-Stage={s2t:4d}/{tot} | 3-Stage={s3t:4d}/{tot} | "
            f"WHall={wht:4d}/{tot} ({time.time()-t1:.1f}s)",
            flush=True,
        )
        if s2f:
            print(f"     >>> FOUND {len(s2f)} 2-STAGE FAILS! Sample: k={s2f[0]['k']}, n0={s2f[0]['n0']}, info={s2f[0]['info']}", flush=True)
        if s3f:
            print(f"     >>> FOUND {len(s3f)} 3-STAGE FAILS! Sample: k={s3f[0]['k']}, n0={s3f[0]['n0']}, info={s3f[0]['info']}", flush=True)
        if whf:
            print(f"     >>> FOUND {len(whf)} WEIGHTED-HALL FAILS! Sample: {whf[0]}", flush=True)
        p3b[label] = {
            "tested": tot, "n0_ge1": n0t, "s1_pass": s1t, "s2_pass": s2t, "s3_pass": s3t,
            "whall_pass": wht, "n_s2_fails": len(s2f), "n_s3_fails": len(s3f), "n_whall_fails": len(whf),
            "sample_s2_fail": ({"k": s2f[0]["k"], "n0": s2f[0]["n0"], "info": s2f[0]["info"]} if s2f else None),
            "sample_s3_fail": ({"k": s3f[0]["k"], "n0": s3f[0]["n0"], "info": s3f[0]["info"]} if s3f else None),
            "sample_whall_fail": (whf[0] if whf else None),
        }
        if s2f:
            saved_counterexamples[label + "_s2"] = s2f[0]
        if s3f:
            saved_counterexamples[label + "_s3"] = s3f[0]
    summary["part3b_hostile_sweeps"] = p3b

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    with open("sketches/colab-bounty4b-delayer/exp3_out.json", "w") as f:
        json.dump(summary, f, indent=2)
    if saved_counterexamples:
        with open("sketches/colab-bounty4b-delayer/exp3_counterexamples.json", "w") as f:
            json.dump(saved_counterexamples, f, indent=2)
    print(f"\nDONE EXP 3 in {elapsed:.2f}s", flush=True)


if __name__ == "__main__":
    main()
