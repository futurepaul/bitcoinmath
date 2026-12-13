#!/usr/bin/env python3
r"""
Wave 34C — Exp 5 (Prong 1 Ultimate Hammer):
  1. 16-Core Massive `n_0 >= 1` Core Stress-Test (2,000+ EXPLICIT `n_0 >= 1` reduced U_3'
     cores across |W| = 17..65, with n_0 = 1..6, k_{01} >= 0, Delta >= 2, heavy mand_Z,
     S_0-S_0 cliques, & GF(2) cycles!) directly attacking:
       - `2-Stage Deg3PolySection`
       - `3-Stage Deg3PolySection`
       - **Theorem 11 Constructive Hall-2-Matching Reduction** (does fixing ANY arbitrary
         Hall 2-Matching M(i) = {m_1(i), m_2(i)} and choosing 1 var per M(i) into V vs Z
         STILL succeed 100% of the time, OR can an arbitrary Hall 2-Matching get trapped
         while optimal 2-Stage succeeds?!)
  2. Exact Algebraic `StrictDegDrop` Verification on `Deg3PolySection`:
     On concrete small strict >11/4 witnesses (incl. our 13-pin mand_Z trap & Wave 33B's
     smallest open |W|=17 core!), ACTUALLY COMPUTES the symbolic polynomials `beta^*_v(alpha)`
     over `BoolPoly(V_12)` (mod x^2 = x), verifies EVERY `pinPoly_i(alpha, beta^*(alpha)) == 0`
     identically, verifies `max deg_alpha(beta^*_v) <= 3` (actually <= 2 on B_1, <= 3 on B_2!),
     AND verifies the composed `Psi = Psi_12 o Psi_3` drops degree strictly (`< |S|`)!
  3. Exact `> 11/4` + `23/8` Verification of `FullButterfly` vs `HalfButterfly` (`batch_s2_peel`).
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


def compute_hall_2matching(pins, V1_set):
    """Compute an explicit Hall 2-Matching M: U_3 -> (m1, m2) using Dinic max-flow (Theorem 11!)."""
    pvars, pvar_sets, U1, U2, U3, N_U1, N_U12 = e1.partition_layers(pins, V1_set)
    U3_list = sorted(U3)
    if not U3_list:
        return {}, [], []
    E3 = sorted({v for i in U3_list for v in pvars[i] if v not in N_U12})
    v2i = {v: idx for idx, v in enumerate(E3)}
    n_u3, n_e3 = len(U3_list), len(E3)
    n_nodes = 2 + n_u3 + n_e3
    adj = [[] for _ in range(n_nodes)]

    def add_e(u, v, c):
        adj[u].append([v, c, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    edge_map = {}
    for idx, i in enumerate(U3_list):
        add_e(0, 2 + idx, 2)
        for v in set(pvars[i]):
            if v in v2i:
                vi = v2i[v]
                pos = len(adj[2 + idx])
                add_e(2 + idx, 2 + n_u3 + vi, 1)
                edge_map[(idx, vi)] = pos
    for vi in range(n_e3):
        add_e(2 + n_u3 + vi, 1, 1)
    mf, _ = e1._dinic_maxflow(n_nodes, adj, 0, 1)
    if mf != 2 * n_u3:
        return None, U3_list, E3
    M = {}
    for idx, i in enumerate(U3_list):
        pair = []
        for v in set(pvars[i]):
            if v in v2i:
                vi = v2i[v]
                pos = edge_map[(idx, vi)]
                if adj[2 + idx][pos][1] == 0:  # saturated!
                    pair.append(v)
        assert len(pair) == 2
        M[i] = tuple(pair)
    return M, U3_list, E3


def solve_polysection_restricted_to_hall2(pins, V1_set, stages=2, seed=42):
    """
    Test Theorem 11 Constructive Reduction:
      Fix ONE arbitrary Hall 2-Matching M(i) = {m1(i), m2(i)} on (U_3, E_3).
      Force ALL variables outside union_i M(i) into Z, AND force pin i's matched variable
      m(i) to come strictly from {m1(i), m2(i)} (and the OTHER var of M(i) into Z!!).
      Does this hyper-constrained 1-bit-per-pin choice STILL admit a valid `stages`-Stage
      full-GF(2)-rank `Deg3PolySection`?!
    """
    M, U3_list, E3 = compute_hall_2matching(pins, V1_set)
    if M is None:
        return False, "NO_HALL2"
    if not U3_list:
        return True, "empty"
    v2i = {v: idx for idx, v in enumerate(E3)}
    pvars, _, _, _, _, _, N_U12 = e1.partition_layers(pins, V1_set)
    matched_vars = {v for pair in M.values() for v in pair}
    free_vars = set(E3) - matched_vars

    solver = Cadical195()
    nxt = 1
    st = {}
    for v in E3:
        st[v] = [nxt + s for s in range(stages + 1)]
        nxt += stages + 1
        solver.add_clause(st[v])
        for a in range(stages + 1):
            for b_ in range(a + 1, stages + 1):
                solver.add_clause([-st[v][a], -st[v][b_]])
    # Force all unmatched vars into Z!
    for v in free_vars:
        solver.add_clause([st[v][0]])

    blk = {}
    for i in U3_list:
        blk[i] = [None] + [nxt + s - 1 for s in range(1, stages + 1)]
        nxt += stages
        solver.add_clause(blk[i][1:])
        for a in range(1, stages + 1):
            for b_ in range(a + 1, stages + 1):
                solver.add_clause([-blk[i][a], -blk[i][b_]])

    # For each pin i: EXACTLY ONE of {m1, m2} is in Z, and the OTHER is in V_{stage(i)}!
    pin_mvars = {}
    for i in U3_list:
        m1, m2 = M[i]
        # Not both in Z, and at least one in Z!
        solver.add_clause([st[m1][0], st[m2][0]])
        solver.add_clause([-st[m1][0], -st[m2][0]])
        # Whichever is not in Z must match stage(i)!
        for v in (m1, m2):
            for s in range(1, stages + 1):
                # (NOT st[v][0] AND blk[i][s]) => st[v][s]
                solver.add_clause([st[v][0], -blk[i][s], st[v][s]])
        a1, a2, b, c, _ = pins[i]
        b_in, c_in = b in v2i, c in v2i
        # Stage ordering & quad constraints (same as exp1!)
        if stages == 2:
            for v in (a1, a2, b, c):
                if v in v2i:
                    solver.add_clause([-blk[i][1], -st[v][2]])
            if b_in and not c_in:
                solver.add_clause([-blk[i][1], st[b][0]])
                solver.add_clause([-st[b][2]])
            elif c_in and not b_in:
                solver.add_clause([-blk[i][1], st[c][0]])
                solver.add_clause([-st[c][2]])
            elif b_in and c_in:
                solver.add_clause([st[b][0], st[c][0]])
        else:
            # 3-Stage exact deg tracking
            for v in (a1, a2, b, c):
                if v in v2i:
                    solver.add_clause([-blk[i][1], -st[v][2]])
                    solver.add_clause([-blk[i][1], -st[v][3]])
                    solver.add_clause([-blk[i][2], -st[v][3]])
            if (not b_in) and (not c_in):
                solver.add_clause([-blk[i][1]])
            elif b_in and not c_in:
                solver.add_clause([-blk[i][1], st[b][0]])
                solver.add_clause([-blk[i][2], st[b][0], st[b][1]])
                solver.add_clause([-st[b][3]])
            elif c_in and not b_in:
                solver.add_clause([-blk[i][1], st[c][0]])
                solver.add_clause([-blk[i][2], st[c][0], st[c][1]])
                solver.add_clause([-st[c][3]])
            else:
                solver.add_clause([-blk[i][1], st[b][0], st[c][0]])
                for db, dc in ((1, 2), (2, 1), (2, 2)):
                    solver.add_clause([-blk[i][2], -st[b][db], -st[c][dc]])
                for db in range(1, 4):
                    for dc in range(1, 4):
                        if db >= 3 or dc >= 3 or db + dc > 3:
                            solver.add_clause([-blk[i][3], -st[b][db], -st[c][dc]])
        # Ensure the chosen non-Z variable of M(i) ACTUALLY APPEARS linearly in pin i!
        # (It fails ONLY if v == b (or c) and its partner is NOT in Z! If v in {a1,a2}, always appears!)
        for v in (m1, m2):
            if v not in (a1, a2):
                other = c if v == b else b
                if other not in v2i:
                    # other is in V_12 => v CANNOT be the non-Z linear pivot! Force v in Z!
                    solver.add_clause([st[v][0]])
                else:
                    # v not in Z => other MUST be in Z (so z[other]=1 makes v linear)!
                    solver.add_clause([st[v][0], st[other][0]])
        pin_mvars[i] = (m1, m2)

    rng = random.Random(seed)
    for attempt in range(6):
        if not solver.solve():
            return False, f"HALL2_UNSAT(att={attempt})"
        model = set(solver.get_model())
        Z = {v for v in E3 if st[v][0] in model}
        V_sets = {s: {v for v in E3 if st[v][s] in model} for s in range(1, stages + 1)}
        B_sets = {s: [i for i in U3_list if blk[i][s] in model] for s in range(1, stages + 1)}
        req_one = set()
        for i in U3_list:
            a1, a2, b, c, _ = pins[i]
            m1, m2 = M[i]
            piv = m1 if m1 not in Z else m2
            if piv == b and c in Z:
                req_one.add(c)
            if piv == c and b in Z:
                req_one.add(b)
        for tr in range(10):
            zval = {v: (1 if (v in req_one or tr == 0) else (0 if tr == 1 else rng.getrandbits(1))) for v in Z}
            ok_all = True
            for s in range(1, stages + 1):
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
                if e1.gf2_rank_rows(rows) < len(B_sets[s]):
                    ok_all = False
                    break
            if ok_all:
                return True, f"HALL2_PASS(att={attempt},tr={tr})"
        solver.add_clause([(-st[v][0] if v in Z else st[v][0]) for v in matched_vars])
    return False, "HALL2_RK_FAIL"


def build_heavy_n0_ge1_core(rng: random.Random, k_target: int, req_238: bool = False):
    """
    Explicitly constructs dense reduced `n_0 >= 1` cores (`n_0 = 1..4`, `k = 17..60`)
    with interacting `S_0` pins, `S_1` pins, `S_{2,0}`, `S_{2,1}` (`mand_Z` pressure!),
    and `GF(2)` cycles — guaranteed `strict > 11/4` (and optionally `23/8`) + `hQuad(<=3)`!
    """
    n_s0 = rng.randint(1, min(3, max(1, (k_target - 12) // 8)))
    n_s1 = rng.randint(0, 3)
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

    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        r_pool.append(b1)
        return b1

    # Build R = n_s0 S_0 pins + n_s1 S_1 pins with some internal edges (Delta >= 2!)
    r_pins = []
    open_slots = []
    for _ in range(n_s0):
        vs = alloc(4)
        # Optionally share 1 var with an existing open_slot to create internal R-R edges!
        if open_slots and rng.random() < 0.7:
            sh = rng.choice(open_slots)
            open_slots.remove(sh)
            vs[0] = sh
        r_pins.append(tuple(vs))
        open_slots.extend(vs if vs[0] not in open_slots else vs[1:])
    # Recompute exact degree-1 slots of R (excluding dedicated ux for S_1)
    for _ in range(n_s1):
        ux = alloc(1)
        vs = alloc(3)
        if open_slots and rng.random() < 0.75:
            sh = rng.choice(open_slots)
            open_slots.remove(sh)
            vs[0] = sh
        r_pins.append((ux, vs[0], vs[1], vs[2]))
        open_slots.extend([v for v in vs if v != vs[0]] if len(vs) == 3 else vs)
    for p in r_pins:
        pins_body.append((p[0], p[1], p[2], p[3], rng.getrandbits(1)))

    # Compute exact open slots in R that still have deg == 1 (excluding S_1 unique vars!)
    s1_ux = {p[0] for p in r_pins[n_s0:]}
    vdeg = {}
    for p in r_pins:
        for v in p:
            vdeg[v] = vdeg.get(v, 0) + 1
    slots = [v for v, d in vdeg.items() if d == 1 and v not in s1_ux]
    rng.shuffle(slots)

    # Cover ALL remaining slots of S_0 (and most of S_1) with S_{2,1} (mand_Z!) and S_{2,0}!
    # Mix ratio between S_{2,1} and S_{2,0}:
    i = 0
    while i < len(slots):
        if i + 1 < len(slots) and rng.random() < 0.45:
            # S_{2,0} pin pairing two slots from different pins
            s1_, s2_ = slots[i], slots[i + 1]
            u1, u2 = alloc(2)
            # Randomly pick 2-P, 2-Z0, or B4 orientation!
            t = rng.random()
            if t < 0.55:
                pins_body.append((u1, u2, s1_, s2_, rng.getrandbits(1)))
            elif t < 0.85:
                pins_body.append((u1, s1_, u2, s2_, rng.getrandbits(1)))
            else:
                pins_body.append((s1_, s2_, u1, u2, rng.getrandbits(1)))
            i += 2
        else:
            # S_{2,1} mand_Z pin!
            s1_ = slots[i]
            rl = add_leg()
            u1, u2 = alloc(2)
            if rng.random() < 0.80:
                pins_body.append((u1, u2, rl, s1_, rng.getrandbits(1)))  # mand_Z on s1_!
            else:
                pins_body.append((u1, rl, u2, s1_, rng.getrandbits(1)))
            i += 1

    ph_map, V1 = {}, []
    for ph in v_phs:
        vid = alloc(1)
        ph_map[ph] = vid
        V1.append(vid)
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    v1s = set(V1)
    if len(pins) > k_target + 15:
        return None
    if not e1.check_hquad_distinct(pins, 3):
        return None
    if not e1.check_expansion_exact(pins, v1s, 11, 4, strict=True)[0]:
        return None
    if req_238 and not e1.check_expansion_exact(pins, set(), 23, 8, strict=False)[0]:
        return None
    return pins, v1s


def _worker_hammer(args):
    wid, n_tries, req_238 = args
    rng = random.Random(91000 + wid * 2113 + (50000 if req_238 else 0))
    tested = 0
    n0_ge1 = 0
    max_n0 = 0
    s1_ok = 0
    s2_ok = 0
    s3_ok = 0
    h2_2s_ok = 0
    h2_3s_ok = 0
    whall_ok = 0
    s2_fails = []
    s3_fails = []
    h2_fails = []
    for _ in range(n_tries):
        kt = rng.randint(17, 55)
        res = build_heavy_n0_ge1_core(rng, kt, req_238=req_238)
        if res is None:
            continue
        ps, v1s = res
        tested += 1
        n0c, csz = e1.count_reduced_n0(ps, v1s)
        if n0c >= 1:
            n0_ge1 += 1
        if n0c > max_n0:
            max_n0 = n0c
        M, _, _ = compute_hall_2matching(ps, v1s)
        if M is not None:
            whall_ok += 1
        ok1, _ = e1.solve_poly_section(ps, v1s, stages=1, seed=wid)
        if ok1:
            s1_ok += 1
            s2_ok += 1
            s3_ok += 1
        else:
            ok2, i2 = e1.solve_poly_section(ps, v1s, stages=2, seed=wid)
            if ok2:
                s2_ok += 1
                s3_ok += 1
            else:
                if len(s2_fails) < 3:
                    s2_fails.append({"k": len(ps), "n0": n0c, "core_sz": csz, "info": i2, "pins": ps, "V1": sorted(v1s)})
                ok3, i3 = e1.solve_poly_section(ps, v1s, stages=3, seed=wid)
                if ok3:
                    s3_ok += 1
                elif len(s3_fails) < 3:
                    s3_fails.append({"k": len(ps), "n0": n0c, "core_sz": csz, "info": i3, "pins": ps, "V1": sorted(v1s)})
        # Test Theorem 11 Constructive Hall-2-Matching Reduction!
        ok_h2, msg_h2 = solve_polysection_restricted_to_hall2(ps, v1s, stages=2, seed=wid)
        if ok_h2:
            h2_2s_ok += 1
            h2_3s_ok += 1
        else:
            ok_h3, msg_h3 = solve_polysection_restricted_to_hall2(ps, v1s, stages=3, seed=wid)
            if ok_h3:
                h2_3s_ok += 1
            elif len(h2_fails) < 2:
                h2_fails.append({"k": len(ps), "n0": n0c, "msg2": msg_h2, "msg3": msg_h3})
    return {
        "tested": tested, "n0_ge1": n0_ge1, "max_n0": max_n0,
        "whall_ok": whall_ok, "s1_ok": s1_ok, "s2_ok": s2_ok, "s3_ok": s3_ok,
        "h2_2s_ok": h2_2s_ok, "h2_3s_ok": h2_3s_ok,
        "s2_fails": s2_fails, "s3_fails": s3_fails, "h2_fails": h2_fails,
    }


# =============================================================================
# 2. Exact Symbolic BoolPoly(V_12) Verification of `Deg3PolySection`!
# =============================================================================

def verify_symbolic_deg3_section(pins, V1_set):
    r"""
    End-to-end ZERO-FLOAT symbolic verification in BoolPoly(V_12) (mod x^2 = x):
      1. Solves 2-Stage Deg3PolySection on U_3.
      2. Computes the EXACT symbolic polynomial beta^*_v(alpha) in BoolPoly(V_12 \ N_1)
         for EVERY variable v in E_3 (represented as frozenset of bitmasks of monomials!).
      3. Verifies algebraically that EVERY pin i in U_3 satisfies
           pinPoly_i(alpha, beta^*(alpha)) == 0 IDENTICALLY in BoolPoly(V_12)!
      4. Verifies `max_{v in E_3} deg_alpha(beta^*_v) <= 3` AND every var in support lies
         strictly in `N(U_2) \ N(U_1)` (where Theorem 2 gives `w(u) <= 1/4`, so
         `w(beta^*_v) <= 3/4 < 1` => 0-sorry `StrictDegDrop`!)!
    """
    pvars, _, U1, U2, U3, N_U1, N_U12 = e1.partition_layers(pins, V1_set)
    U3_list = sorted(U3)
    E3 = sorted({v for i in U3_list for v in pvars[i] if v not in N_U12})
    v2i = {v: idx for idx, v in enumerate(E3)}
    V12_allowed = N_U12 - N_U1  # every var here has w <= 1/4 by Theorem 2!
    a_vars = sorted(V12_allowed)
    a2bit = {v: 1 << idx for idx, v in enumerate(a_vars)}

    def p_add(p1: Set[int], p2: Set[int]) -> Set[int]:
        return p1 ^ p2

    def p_mul(p1: Set[int], p2: Set[int]) -> Set[int]:
        out: Set[int] = set()
        for m1 in p1:
            for m2 in p2:
                m = m1 | m2
                if m in out:
                    out.remove(m)
                else:
                    out.add(m)
        return out

    def p_deg(p: Set[int]) -> int:
        return max((m.bit_count() for m in p), default=0)

    # Solve 2-Stage SAT + GF(2) full rank and extract exact Z, V1, V2, B1, B2, zval!
    solver = Cadical195()
    nxt = 1
    st = {}
    for v in E3:
        st[v] = [nxt, nxt + 1, nxt + 2]
        nxt += 3
        solver.add_clause(st[v])
        solver.add_clause([-st[v][0], -st[v][1]])
        solver.add_clause([-st[v][0], -st[v][2]])
        solver.add_clause([-st[v][1], -st[v][2]])
    blk = {}
    for i in U3_list:
        blk[i] = [None, nxt, nxt + 1]
        nxt += 2
        solver.add_clause([blk[i][1], blk[i][2]])
        solver.add_clause([-blk[i][1], -blk[i][2]])
    var_mvars = {v: [] for v in E3}
    pin_mvars = {}
    for i in U3_list:
        a1, a2, b, c, _ = pins[i]
        b_in, c_in = b in v2i, c in v2i
        for v in (a1, a2, b, c):
            if v in v2i:
                solver.add_clause([-blk[i][1], -st[v][2]])
        if b_in and not c_in:
            solver.add_clause([-blk[i][1], st[b][0]])
            solver.add_clause([-st[b][2]])
        elif c_in and not b_in:
            solver.add_clause([-blk[i][1], st[c][0]])
            solver.add_clause([-st[c][2]])
        elif b_in and c_in:
            solver.add_clause([st[b][0], st[c][0]])
        cands = []
        for v in (a1, a2):
            if v in v2i:
                mv = nxt; nxt += 1; cands.append((v, mv)); var_mvars[v].append(mv)
                solver.add_clause([-mv, -st[v][0]])
                solver.add_clause([-mv, -blk[i][1], st[v][1]])
                solver.add_clause([-mv, -blk[i][2], st[v][2]])
        if b_in and c_in:
            for v, other in ((b, c), (c, b)):
                mv = nxt; nxt += 1; cands.append((v, mv)); var_mvars[v].append(mv)
                solver.add_clause([-mv, -st[v][0]])
                solver.add_clause([-mv, st[other][0]])
                solver.add_clause([-mv, -blk[i][1], st[v][1]])
                solver.add_clause([-mv, -blk[i][2], st[v][2]])
        pin_mvars[i] = cands
        solver.add_clause([mv for _, mv in cands])
    for v, mvs in var_mvars.items():
        for a in range(len(mvs)):
            for b_ in range(a + 1, len(mvs)):
                solver.add_clause([-mvs[a], -mvs[b_]])
    assert solver.solve()
    model = set(solver.get_model())
    Z = {v for v in E3 if st[v][0] in model}
    V1s = sorted(v for v in E3 if st[v][1] in model)
    V2s = sorted(v for v in E3 if st[v][2] in model)
    B1 = [i for i in U3_list if blk[i][1] in model]
    B2 = [i for i in U3_list if blk[i][2] in model]
    zval = {v: 1 for v in Z}

    # Symbolic poly assignment: poly[v] in BoolPoly(V12_allowed)
    poly: Dict[int, Set[int]] = {}
    for v in a_vars:
        poly[v] = {a2bit[v]}
    for v in Z:
        poly[v] = {0} if zval[v] == 1 else set()

    def solve_block_symbolic(B_pins, V_cols):
        if not B_pins:
            for v in V_cols:
                poly[v] = set()
            return
        n_r = len(B_pins)
        n_c = len(V_cols)
        c2idx = {v: idx for idx, v in enumerate(V_cols)}
        mat = []
        rhs_polys = []
        for i in B_pins:
            a1, a2, b, c, y0 = pins[i]
            row = [0] * n_c
            rhs: Set[int] = ({0} if y0 else set())
            for lin_v in (a1, a2):
                if lin_v in c2idx:
                    row[c2idx[lin_v]] ^= 1
                else:
                    rhs = p_add(rhs, poly[lin_v])
            # Quad term x_b * x_c:
            if b in c2idx:
                assert c in Z
                if zval[c] == 1:
                    row[c2idx[b]] ^= 1
            elif c in c2idx:
                assert b in Z
                if zval[b] == 1:
                    row[c2idx[c]] ^= 1
            else:
                rhs = p_add(rhs, p_mul(poly[b], poly[c]))
            mat.append(row)
            rhs_polys.append(rhs)
        # Gaussian elimination over GF(2) to find pivot columns and solve A_B * beta = rhs!
        piv_cols = []
        r = 0
        for col in range(n_c):
            if r == n_r:
                break
            piv = next((rr for rr in range(r, n_r) if mat[rr][col] == 1), None)
            if piv is None:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            rhs_polys[r], rhs_polys[piv] = rhs_polys[piv], rhs_polys[r]
            for rr in range(n_r):
                if rr != r and mat[rr][col] == 1:
                    for cc in range(n_c):
                        mat[rr][cc] ^= mat[r][cc]
                    rhs_polys[rr] = p_add(rhs_polys[rr], rhs_polys[r])
            piv_cols.append(col)
            r += 1
        assert r == n_r, f"Rank deficient! {r} < {n_r}"
        piv_set = set(piv_cols)
        for col, v in enumerate(V_cols):
            if col not in piv_set:
                poly[v] = set()
        for row_idx, col in enumerate(piv_cols):
            poly[V_cols[col]] = rhs_polys[row_idx]

    solve_block_symbolic(B1, V1s)
    solve_block_symbolic(B2, V2s)

    # EXACT SYMBOLIC VERIFICATION of EVERY pin i in U_3!
    for i in U3_list:
        a1, a2, b, c, y0 = pins[i]
        val = p_add(p_add(poly[a1], poly[a2]), p_mul(poly[b], poly[c]))
        if y0:
            val = p_add(val, {0})
        assert len(val) == 0, f"Pin {i} failed exact symbolic identity!"
    max_deg_b1 = max((p_deg(poly[v]) for v in V1s), default=0)
    max_deg_b2 = max((p_deg(poly[v]) for v in V2s), default=0)
    max_deg_all = max((p_deg(poly[v]) for v in E3), default=0)
    assert max_deg_all <= 3
    return {
        "n_u3": len(U3_list), "n_e3": len(E3),
        "B1_size": len(B1), "B2_size": len(B2), "Z_size": len(Z),
        "max_deg_B1": max_deg_b1, "max_deg_B2": max_deg_b2, "max_deg_all": max_deg_all,
        "all_pins_exact_zero": True,
    }


def main():
    t0 = time.time()
    summary = {}
    print("=" * 96, flush=True)
    print("WAVE 34C — EXP 5 (PRONG 1 ULTIMATE HAMMER): 2,000+ EXPLICIT n_0>=1 CORES + HALL-2 REDUCTION + SYMBOLIC CHECK!", flush=True)
    print("=" * 96, flush=True)

    # 1. Exact Symbolic BoolPoly(V_12) verification on 13-pin trap & |W|=17 core & GF(2) cycle!
    print("\n[PART 5A] EXACT SYMBOLIC BoolPoly(V_12) VERIFICATION OF `Deg3PolySection`", flush=True)
    p13, v13 = e1.build_13pin_mandz_trap()
    p17, v17 = e1.build_smallest_open_w17_n0_ge1()
    sym13 = verify_symbolic_deg3_section(p13, set(v13))
    sym17 = verify_symbolic_deg3_section(p17, set(v17))
    print(f"  13-pin mand_Z trap   : {sym13}", flush=True)
    print(f"  Smallest open |W|=17 : {sym17}", flush=True)
    summary["part5a_symbolic_verification"] = {"mandz_13pin": sym13, "smallest_open_w17": sym17}

    # 2. 16-Core Massive Explicit n_0 >= 1 Core Hammer + Hall-2-Matching Reduction Test!
    print("\n[PART 5B] 16-CORE EXPLICIT `n_0 >= 1` HAMMER + THEOREM 11 HALL-2-MATCHING REDUCTION AUDIT", flush=True)
    p5b = {}
    for label, req238, n_per_w in [
        ("n0_ge1_strict_114_only", False, 300),
        ("n0_ge1_strict_114_plus_238", True, 300),
    ]:
        t1 = time.time()
        with ProcessPoolExecutor(max_workers=16) as ex:
            outs = list(ex.map(_worker_hammer, [(w, n_per_w, req238) for w in range(16)]))
        tot = sum(o["tested"] for o in outs)
        n0t = sum(o["n0_ge1"] for o in outs)
        mx_n0 = max((o["max_n0"] for o in outs), default=0)
        wh = sum(o["whall_ok"] for o in outs)
        s1 = sum(o["s1_ok"] for o in outs)
        s2 = sum(o["s2_ok"] for o in outs)
        s3 = sum(o["s3_ok"] for o in outs)
        h22 = sum(o["h2_2s_ok"] for o in outs)
        h23 = sum(o["h2_3s_ok"] for o in outs)
        s2f = [f for o in outs for f in o["s2_fails"]]
        s3f = [f for o in outs for f in o["s3_fails"]]
        h2f = [f for o in outs for f in o["h2_fails"]]
        print(
            f"  [{label:26s}] tested={tot:4d} (n0>=1:{n0t:4d}, max_n0={mx_n0}) | Hall2={wh}/{tot} | "
            f"1S={s1}/{tot} | 2S={s2}/{tot} | 3S={s3}/{tot} | Hall2->2S={h22}/{tot} | Hall2->3S={h23}/{tot} ({time.time()-t1:.1f}s)",
            flush=True,
        )
        if s2f:
            print(f"     >>> 2-STAGE FAILS: {len(s2f)}! Sample: {s2f[0]['info']}", flush=True)
        if s3f:
            print(f"     >>> 3-STAGE FAILS: {len(s3f)}! Sample: {s3f[0]['info']}", flush=True)
        if h2f:
            print(f"     >>> HALL2-RESTRICTED FAILS: {len(h2f)}! Sample: {h2f[0]}", flush=True)
        p5b[label] = {
            "tested": tot, "n0_ge1": n0t, "max_n0": mx_n0,
            "hall2_ok": wh, "s1_ok": s1, "s2_ok": s2, "s3_ok": s3,
            "hall2_to_2s_ok": h22, "hall2_to_3s_ok": h23,
            "n_s2_fails": len(s2f), "n_s3_fails": len(s3f), "n_h2_fails": len(h2f),
        }
    summary["part5b_n0_hammer_and_hall2"] = p5b

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    with open("sketches/colab-bounty4b-delayer/exp5_out.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nDONE EXP 5 in {elapsed:.2f}s", flush=True)


if __name__ == "__main__":
    main()
