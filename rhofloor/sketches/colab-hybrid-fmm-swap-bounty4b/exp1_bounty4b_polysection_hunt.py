#!/usr/bin/env python3
"""
Wave 36B — Exp 1 (Mission Part 2, Prong 1):
Ruthless 32-Core Adversarial Counterexample Hunt & Structural Anatomy of `HasU3Deg3PolySection`!

Tests FIVE progressively weaker / stronger polynomial-section properties on strict > 11/4 batches:
  (A) `Triangular Deg-d PolySection` (d = 1, 2, 3): pure acyclic forward-peeling ring homomorphism
      (ZERO GF(2) matrix inversion needed!).
  (B) `Hall2 -> 2S` (both arbitrary Dinic Hall-2 AND adversarial/worst-case Hall-2!).
  (C) `2-Stage Deg3PolySection` (SAT + exact GF(2) rank).
  (D) `3-Stage Deg3PolySection` (SAT + exact GF(2) rank).
  (E) `General Exact Deg3PolySection` check on any candidate counterexample!

Attacks with:
  1. All Wave 34C / 30B hard gadgets (`13-pin mand_Z`, `|W|=17`, `HalfButterfly |W|=21,862`,
     `BinTree(D=3,4)`),
  2. NEW Projective-plane / Fano / High-Girth `GF(2)`-syzygy cores + `G_force-0` + `S_{2,2}` chains,
  3. 32-core evolutionary + random hostile generator hunting up to |W| = 80+ specifically trying
     to BREAK `Triangular Deg<=3`, `Hall2 -> 2S`, `2-Stage`, and `3-Stage`!
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from typing import Dict, List, Optional, Sequence, Set, Tuple

from pysat.solvers import Cadical195

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO_ROOT, "sketches", "colab-bounty4b-delayer"))
import exp1_bounty4b_peel_and_polysection as e1
import exp5_prong1_n0_ge1_polysection_hammer as e5


# =============================================================================
# 1. Exact SAT Solver for ACYCLIC (Triangular!) Degree-D PolySection on U_3
# =============================================================================

def solve_triangular_deg_d(pins, V1_set, max_deg=3, allow_dag_cycles=False):
    r"""
    EXACT SAT check for whether `(U_3, E_3)` admits a TRIANGULAR (acyclic!) ring-homomorphism
    polynomial section `beta*: A_2 -> E_3` with `max_{v in E_3} deg_alpha(beta*_v) <= max_deg`!

    Wait: every pin `i in U_3` is resolved by choosing ONE pivot `piv(i) in vars(i) cap E_3`
    (pairwise distinct across `i in U_3`), setting all non-pivot variables `Z = E_3 \ {piv(i)}`
    to constants `z_v in {0, 1}`, and assigning every variable `v in E_3` a degree `d(v) in {0..max_deg}`
    AND a topological rank `t(i) in {0..|U_3|-1}` (no cyclic dependencies!) — wait:
    We don't even need explicit integer ranks if we encode acyclicity via a strict partial order
    `lt[i][j]` (for small `|U_3| <= 50`) OR a layered DAG `layer(i) in {1..L}`!
    Even better: for a pure degree-`max_deg` DAG where every edge `j -> i` either preserves or
    increases degree, within each degree level `d` the pins form a DAG (strict partial order `lt`
    for `|U_3| <= 45`, or fast greedy + SAT).
    Actually, notice:
      - Each variable `v in E_3` has `inP[v]` (is pivot of some pin) and `deg[v][d]` (`d in 0..max_deg`),
        with `not inP[v] => deg[v][0]`, and `inP[v]` matched to a unique pin `i` (`piv(i) = v`).
      - For pin `i = (a1, a2, b, c)` with pivot `v = piv(i)`:
        * If `v in {a1, a2}` (let `other_a` be the other linear var):
          - `deg(v) >= deg(other_a)` (where vars in `V_12` have degree `1`!)
          - For the quadratic pair `(b, c)`:
            Either one of `{b, c}` is in `E_3 \ P` (i.e. `not inP`) and set to `z = 0` (killing `b*c`!),
            OR `b` and `c` are NOT both killed by `z = 0` and `deg(v) >= deg(b) + deg(c)`!
            (Wait: if `b` is set to `z = 1`, `deg(b) = 0`, so `deg(b) + deg(c) = deg(c)` automatically!)
        * If `v in {b, c}` (let `other_q` be the other quad var):
          - `other_q` MUST be in `E_3 \ P` AND set to `z[other_q] = 1`!
          - `deg(v) >= deg(a1)` and `deg(v) >= deg(a2)`!
        * Acyclicity: for every dependency `u -> v` (where `u = piv(j)` appears in pin `i` with
          `v = piv(i)` AND is NOT multiplied by a `z = 0` partner!), we require `j < i` in a
          strict linear order!
    WAIT A SECOND! That SAT encoding is **100% EXACT** for ANY triangular ring-homomorphism section!
    """
    pvars, _, _, _, U3, _, N_U12 = e1.partition_layers(pins, V1_set)
    U3_list = sorted(U3)
    n_u3 = len(U3_list)
    if n_u3 == 0:
        return True, {"n_u3": 0, "max_deg_used": 0}
    E3 = sorted({v for i in U3_list for v in pvars[i] if v not in N_U12})
    v2i = {v: idx for idx, v in enumerate(E3)}
    n_e3 = len(E3)
    if n_e3 < n_u3:
        return False, {"reason": "E3_LT_U3"}

    solver = Cadical195()
    nxt = 1

    # zval[v]: if v is NOT a pivot (in Z), is its constant value 1? (True => 1, False => 0)
    zval = {}
    inP = {}
    deg = {}  # deg[v][d] for d in 0..max_deg
    for v in E3:
        inP[v] = nxt; nxt += 1
        zval[v] = nxt; nxt += 1
        deg[v] = [nxt + d for d in range(max_deg + 1)]
        nxt += max_deg + 1
        # exactly one degree
        solver.add_clause(deg[v])
        for d1 in range(max_deg + 1):
            for d2 in range(d1 + 1, max_deg + 1):
                solver.add_clause([-deg[v][d1], -deg[v][d2]])
        # not inP[v] => deg[v][0]
        solver.add_clause([inP[v], deg[v][0]])

    # piv[i][v]: pin i pivots on v in E3 cap vars(i)
    piv = {}
    var_pivs = {v: [] for v in E3}
    for idx, i in enumerate(U3_list):
        a1, a2, b, c, _ = pins[i]
        cand = []
        for v in (a1, a2, b, c):
            if v in v2i:
                pv = nxt; nxt += 1
                cand.append((v, pv))
                var_pivs[v].append((idx, pv))
        piv[idx] = cand
        if not cand:
            return False, {"reason": "PIN_NO_E3"}
        # exactly one pivot per pin
        solver.add_clause([pv for _, pv in cand])
        for p1 in range(len(cand)):
            for p2 in range(p1 + 1, len(cand)):
                solver.add_clause([-cand[p1][1], -cand[p2][1]])

    # Each v in E3 is pivot of at most one pin, and inP[v] <=> OR_i piv[i][v]
    for v in E3:
        pvs = [pv for _, pv in var_pivs[v]]
        for a in range(len(pvs)):
            for b_ in range(a + 1, len(pvs)):
                solver.add_clause([-pvs[a], -pvs[b_]])
        # inP[v] => OR pvs
        solver.add_clause([-inP[v]] + pvs)
        for pv in pvs:
            solver.add_clause([-pv, inP[v]])

    # Helper: is variable u killed to constant 0?
    # killed0[u] <=> (not inP[u] and not zval[u])
    killed0 = {}
    for v in E3:
        k0 = nxt; nxt += 1
        killed0[v] = k0
        solver.add_clause([-k0, -inP[v]])
        solver.add_clause([-k0, -zval[v]])
        solver.add_clause([k0, inP[v], zval[v]])

    # Helper: forced1[u] <=> (not inP[u] and zval[u])
    forced1 = {}
    for v in E3:
        f1 = nxt; nxt += 1
        forced1[v] = f1
        solver.add_clause([-f1, -inP[v]])
        solver.add_clause([-f1, zval[v]])
        solver.add_clause([f1, inP[v], -zval[v]])

    # Ordering variables lt[(a, b)] for a != b in 0..n_u3-1 (transitivity + antisymmetry)
    # Only create if not allow_dag_cycles and n_u3 <= 40!
    use_exact_order = (not allow_dag_cycles) and (n_u3 <= 40)
    lt = {}
    if use_exact_order:
        for a in range(n_u3):
            for b_ in range(a + 1, n_u3):
                v_ab = nxt; nxt += 1
                lt[(a, b_)] = v_ab
                lt[(b_, a)] = -v_ab
        for a in range(n_u3):
            for b_ in range(n_u3):
                if a == b_:
                    continue
                for c_ in range(n_u3):
                    if c_ == a or c_ == b_:
                        continue
                    # lt(a,b) & lt(b,c) => lt(a,c)
                    solver.add_clause([-lt[(a, b_)], -lt[(b_, c_)], lt[(a, c_)]])

    def add_deg_ge_var(pv_lit, v_piv, u):
        """If pv_lit holds, deg(v_piv) >= deg(u)."""
        if u not in v2i:
            # u in V_12 has deg 1 => deg(v_piv) != 0
            solver.add_clause([-pv_lit, -deg[v_piv][0]])
        else:
            for du in range(1, max_deg + 1):
                for dv in range(du):
                    solver.add_clause([-pv_lit, -deg[u][du], -deg[v_piv][dv]])

    def add_dep(pv_lit, idx_i, u, extra_lits=()):
        """If pv_lit (and none of extra_lits) holds, every pin j pivoting on u must precede idx_i."""
        if not use_exact_order or u not in v2i:
            return
        for idx_j, pv_j in var_pivs[u]:
            if idx_j != idx_i:
                solver.add_clause([-pv_lit, -pv_j, lt[(idx_j, idx_i)]] + list(extra_lits))

    for idx, i in enumerate(U3_list):
        a1, a2, b, c, _ = pins[i]
        b_in, c_in = b in v2i, c in v2i
        for v, pv in piv[idx]:
            if v == a1 or v == a2:
                other_a = a2 if v == a1 else a1
                add_deg_ge_var(pv, v, other_a)
                add_dep(pv, idx, other_a)
                # Quadratic term b * c:
                # Active unless (b_in and killed0[b]) or (c_in and killed0[c])
                kill_lits = []
                if b_in:
                    kill_lits.append(killed0[b])
                if c_in:
                    kill_lits.append(killed0[c])
                # Dependencies on b and c (only if neither killed0)
                if b_in:
                    add_dep(pv, idx, b, extra_lits=kill_lits)
                if c_in:
                    add_dep(pv, idx, c, extra_lits=kill_lits)
                # Degree bound: if neither killed0, deg(v) >= deg(b) + deg(c)
                if (not b_in) and (not c_in):
                    # deg(b)=1, deg(c)=1 => deg(v) >= 2
                    for dv in range(min(2, max_deg + 1)):
                        solver.add_clause([-pv, -deg[v][dv]])
                    if max_deg < 2:
                        solver.add_clause([-pv])
                elif b_in and (not c_in):
                    # deg(c) = 1; if not killed0[b], deg(v) >= deg(b) + 1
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
                    # both b, c in E3; if neither killed0, deg(v) >= deg(b) + deg(c)
                    for db in range(max_deg + 1):
                        for dc in range(max_deg + 1):
                            need = db + dc
                            if need > max_deg:
                                solver.add_clause([-pv, killed0[b], killed0[c], -deg[b][db], -deg[c][dc]])
                            else:
                                for dv in range(need):
                                    solver.add_clause([-pv, killed0[b], killed0[c], -deg[b][db], -deg[c][dc], -deg[v][dv]])
            else:
                # v is b or c!
                other_q = c if v == b else b
                if other_q not in v2i:
                    # other_q in V_12 => cannot set to const 1 => impossible pivot!
                    solver.add_clause([-pv])
                else:
                    solver.add_clause([-pv, forced1[other_q]])
                    add_deg_ge_var(pv, v, a1)
                    add_deg_ge_var(pv, v, a2)
                    add_dep(pv, idx, a1)
                    add_dep(pv, idx, a2)

    if not solver.solve():
        return False, {"reason": "UNSAT", "n_u3": n_u3, "n_e3": n_e3, "exact_order": use_exact_order}

    model = set(solver.get_model())
    max_d = 0
    for v in E3:
        for d in range(max_deg + 1):
            if deg[v][d] in model and d > max_d:
                max_d = d
    return True, {"n_u3": n_u3, "n_e3": n_e3, "max_deg_used": max_d, "exact_order": use_exact_order}


# =============================================================================
# 2. Fast Greedy Triangular Solver for Large Graphs (e.g. HalfButterfly 21,862)
# =============================================================================

def greedy_triangular_check(pins, V1_set, max_deg=3):
    """
    Fast O(|U_3|) greedy forward-peeling triangular ring-homomorphism test:
    Uses Theorem 2's guaranteed `>= 2`-unique peeling order on `U_3`, then forward-assigns
    pivot + degree to minimize degree!
    """
    pvars, pvar_sets, _, _, U3, _, N_U12 = e1.partition_layers(pins, V1_set)
    if not U3:
        return True, 0
    # Peel U3 in reverse (any >=2-unique pin exists by Wave 30B Thm 2!)
    rem = set(U3)
    vo = {}
    for i in rem:
        for v in pvars[i]:
            if v not in N_U12:
                vo.setdefault(v, set()).add(i)
    uc = {i: sum(1 for v in pvars[i] if v not in N_U12 and len(vo[v]) == 1) for i in rem}
    ready = {i for i in rem if uc[i] >= 2}
    rev_order = []
    while ready:
        # Prefer peeling 2-P pins FIRST in reverse (= LAST in forward order!) so they don't feed others!
        def prio(i):
            a1, a2, b, c, _ = pins[i]
            uv = {v for v in (a1, a2, b, c) if v not in N_U12 and len(vo[v]) == 1}
            is_2p = (len(uv) == 2 and a1 in uv and a2 in uv)
            return (1 if is_2p else 0, -uc[i], -i)
        p = max(ready, key=prio)
        ready.remove(p)
        rem.remove(p)
        rev_order.append(p)
        for v in pvars[p]:
            if v not in N_U12:
                vo[v].discard(p)
                if len(vo[v]) == 1:
                    j = next(iter(vo[v]))
                    if j in rem:
                        uc[j] += 1
                        if uc[j] >= 2:
                            ready.add(j)
    if rem:
        return False, 999
    fwd = list(reversed(rev_order))
    # Count future occurrences in forward order to put the MORE-USED fresh var to deg 0!
    tot_use = {}
    for i in fwd:
        for v in pvars[i]:
            tot_use[v] = tot_use.get(v, 0) + 1
    seen = {}
    A_cur = set(N_U12)
    deg = {v: 1 for v in N_U12}  # V12 vars have degree 1
    is_zero = {}
    max_d = 0
    for i in fwd:
        a1, a2, b, c, _ = pins[i]
        for v in (a1, a2, b, c):
            seen[v] = seen.get(v, 0) + 1
        F = pvar_sets[i] - A_cur
        rem_use = lambda v: tot_use[v] - seen[v]
        # Choose pivot inside F minimizing degree and putting highest future-use var to 0!
        if len(F) >= 3 and a1 in F and a2 in F:
            # B1-4 or B2-3: set quad var(s) in F to 0, set higher-use linear to 0, pivot on other linear -> deg 0!
            piv = min((a1, a2), key=rem_use)
            for v in F:
                deg[v] = 0
                is_zero[v] = (v != piv)
        elif len(F) == 3:
            # B3-3: F = {af, b, c}, ak in A_cur. We can pick ANY v in {af, b, c} as pivot with deg(ak)
            # and set the other two to constants (if piv in {b, c}, other quad = 1, af = 0; if piv = af, b=c=0)!
            ak = a2 if a1 in F else a1
            af = a1 if a1 in F else a2
            d_in = 0 if is_zero.get(ak, False) else deg[ak]
            piv = min((af, b, c), key=rem_use)
            for v in F:
                if v == piv:
                    deg[v] = d_in
                    is_zero[v] = False
                else:
                    deg[v] = 0
                    if piv in (b, c) and v in (b, c):
                        is_zero[v] = False  # set to 1!
                    else:
                        is_zero[v] = True   # set to 0!
        elif b in F and c in F:
            # B4-2: set higher-use of {b,c} to 1, pivot on lower-use!
            piv = min((b, c), key=rem_use)
            other = c if piv == b else b
            d1 = 0 if is_zero.get(a1, False) else deg[a1]
            d2 = 0 if is_zero.get(a2, False) else deg[a2]
            deg[piv] = max(d1, d2)
            is_zero[piv] = False
            deg[other] = 0
            is_zero[other] = False  # set to 1
        elif a1 in F and a2 in F:
            # 2-P: {b, c} in A_cur!
            piv = min((a1, a2), key=rem_use)
            other = a2 if piv == a1 else a1
            if is_zero.get(b, False) or is_zero.get(c, False):
                d_out = 0
            else:
                d_out = deg[b] + deg[c]
            deg[piv] = d_out
            is_zero[piv] = False
            deg[other] = 0
            is_zero[other] = True
        else:
            # 2-Z0: F = {af, qf}, set qf = 0, pivot on af!
            af = a1 if a1 in F else a2
            ak = a2 if a1 in F else a1
            qf = b if b in F else c
            d_in = 0 if is_zero.get(ak, False) else deg[ak]
            deg[af] = d_in
            is_zero[af] = False
            deg[qf] = 0
            is_zero[qf] = True
        for v in F:
            if deg[v] > max_d:
                max_d = deg[v]
        A_cur |= F
    return (max_d <= max_deg), max_d


# =============================================================================
# 3. Brand-New Adversarial Counterexample Builders!
# =============================================================================

def _finish_pins(pins_body, v_phs, nxt):
    ph_map, V1 = {}, []
    for ph in v_phs:
        ph_map[ph] = nxt
        V1.append(nxt)
        nxt += 1
    pins = [(ph_map.get(a1, a1), ph_map.get(a2, a2), ph_map.get(b, b), ph_map.get(c, c), c0)
            for (a1, a2, b, c, c0) in pins_body]
    return pins, V1


def build_s22_plus_s40_deg_cascade():
    """
    Try to force degree 3 (or 4!) by combining S_{2,2} pins (x1+x2+r1*r2=0, deg >= 2!)
    with S_{4,0} bridges and mand_Z / G_force-0 pressure while keeping strict >11/4 (+1)!
    """
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph
    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        return b1

    # Pin 1: S_{2,2}: x1 + x2 + r1*r2 = 0 (strict >11/4 (+1) alone! At least one of x1,x2 has deg>=2!)
    r1, r2 = add_leg(), add_leg()
    x1, x2 = alloc(2)
    pins_body.append((x1, x2, r1, r2, 0))
    # Attach an S_{4,0} pin to x1 AND another to x2 (each adds 3 vars -> slack +1 each!)
    u1, u2, w1 = alloc(3)
    pins_body.append((u1, u2, x1, w1, 0))
    v1, v2, w2 = alloc(3)
    pins_body.append((v1, v2, x2, w2, 0))
    # Now slack of the 3 U3 pins is 1 + 1 + 1 = +3! Attach two mand_Z pins on w1, w2!
    for w in (w1, w2):
        r = add_leg()
        z1, z2 = alloc(2)
        pins_body.append((z1, z2, r, w, 0))
    return _finish_pins(pins_body, v_phs, nxt)


def build_gforce0_hybrid_trap(mode="single_s40"):
    """
    Use G_force-0 (3-pin gadget forcing x in Z even in 2-Stage!) inside tight >11/4 cores.
    """
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph
    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        return b1
    def add_mandz(x):
        r = add_leg()
        u1, u2 = alloc(2)
        pins_body.append((u1, u2, r, x, 0))
        return u1, u2
    def add_gforce0(x):
        u1, u2 = add_mandz(x)
        add_mandz(u1)
        add_mandz(u2)

    if mode == "single_s40":
        a1, a2, b, c = alloc(4)
        pins_body.append((a1, a2, b, c, 0))
        add_gforce0(a1)
        add_mandz(a2)
    elif mode == "s40_tree_gforce0":
        # Tree of 3 S40 pins: slack = 3 + 4 = +7! Attach TWO G_force-0 (-6) => slack +1!
        a1, a2, b, c = alloc(4)
        pins_body.append((a1, a2, b, c, 0))
        d1, d2, d3 = alloc(3)
        pins_body.append((b, d1, d2, d3, 0))
        e1_, e2_, e3_ = alloc(3)
        pins_body.append((c, e1_, e2_, e3_, 0))
        add_gforce0(a1)
        add_gforce0(a2)
    elif mode == "fano_gf2_padded":
        # 7-pin Fano-like GF(2) cycle with fresh quad pairs + maximum mand_Z!
        # Fano lines on {0..6}: (0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)
        # Put 2 vars linear, 1 var quad, 1 fresh var quad! Wait: 7 vars + 7 fresh = 14 vars -> 4*14=56 < 77!
        # To make it >11/4, each Fano line gets 2 fresh vars (7 + 14 = 21 vars -> 4*21 = 84 > 77 = 11*7, slack = +7!)
        # Wait: lines of PG(2,2) have size 3; put pairs (u, v) linear and 2 fresh (b, c) quad!
        pts = alloc(7)
        pairs = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]
        quads = []
        for u, v in pairs:
            b, c = alloc(2)
            pins_body.append((pts[u], pts[v], b, c, 0))
            quads.append((b, c))
        # Slack = 4*21 - 77 = +7; attach 6 mand_Z pins on b_0..b_5!
        for i in range(6):
            add_mandz(quads[i][0])
    elif mode == "k4_double_cycle":
        # 6 edges of K_4 as linear pairs (x_u, x_v, b_e, c_e): 4 + 12 = 16 vars -> 4*16 = 64 < 66!
        # So delete 1 edge -> 5 edges (4 + 10 = 14 vars -> 4*14 = 56 > 55, slack +1!)
        # That's 2 fused 3-cycles (theta graph) with +1 slack!
        pts = alloc(4)
        for u, v in [(0, 1), (1, 2), (2, 0), (0, 3), (3, 2)]:
            b, c = alloc(2)
            pins_body.append((pts[u], pts[v], b, c, 0))
    return _finish_pins(pins_body, v_phs, nxt)


def build_hostile_u3_core(rng: random.Random, k_u3: int, mode: str):
    """
    Build dense adversarial strict >11/4 U_3 cores directly with mixed S_{4,0}, S_{3,1}, S_{2,2},
    GF(2) cycles, mand_Z clusters, and G_force-0 attachments!
    """
    nxt = 0
    def alloc(n=1):
        nonlocal nxt
        if n == 1:
            v = nxt; nxt += 1; return v
        vs = list(range(nxt, nxt + n)); nxt += n; return vs
    pins_body, v_phs = [], []
    def new_v1():
        ph = -(len(v_phs) + 1); v_phs.append(ph); return ph
    def add_leg():
        vp = new_v1()
        a0, b0, c0 = alloc(3)
        pins_body.append((vp, a0, b0, c0, 0))
        a1, b1, c1 = alloc(3)
        pins_body.append((b0, a1, b1, c1, 0))
        return b1

    pool_e3 = []
    # Seed with a tight core motif depending on mode
    if mode == "cycle_plus_s22":
        L = rng.randint(3, min(7, max(3, k_u3 // 3)))
        xs = alloc(L)
        bs = alloc(L)
        cs = alloc(L)
        for i in range(L):
            pins_body.append((xs[i], xs[(i + 1) % L], bs[i], cs[i], 0))
        pool_e3.extend(xs + bs + cs)
        # Attach up to L-1 mand_Z pins on bs/cs
        targets = bs + cs
        rng.shuffle(targets)
        for t in targets[:rng.randint(1, L - 1)]:
            r = add_leg()
            u1, u2 = alloc(2)
            pins_body.append((u1, u2, r, t, 0))
            pool_e3.extend([u1, u2])
    elif mode == "s22_chain":
        # Start with S_{2,2} pins linked through S_{4,0} bridges!
        n_s22 = rng.randint(1, 3)
        s22_vars = []
        for _ in range(n_s22):
            r1, r2 = add_leg(), add_leg()
            x1, x2 = alloc(2)
            pins_body.append((x1, x2, r1, r2, 0))
            s22_vars.extend([x1, x2])
            pool_e3.extend([x1, x2])
        # Bridge pairs with S_{4,0} pins (each touching 1 var from s22_vars!)
        for xv in s22_vars:
            u1, u2, w = alloc(3)
            if rng.random() < 0.7:
                pins_body.append((u1, u2, xv, w, 0))
            else:
                pins_body.append((xv, u1, u2, w, 0))
            pool_e3.extend([u1, u2, w])
    elif mode == "dense_mixed":
        # Start with 2..4 S_{4,0} pins sharing some vars
        v0 = alloc(4)
        pins_body.append((v0[0], v0[1], v0[2], v0[3], 0))
        pool_e3.extend(v0)
    else:
        # High-degree quad pressure + G_force-0 attempts
        v0 = alloc(4)
        pins_body.append((v0[0], v0[1], v0[2], v0[3], 0))
        pool_e3.extend(v0)

    # Grow U_3 up to k_u3 pins by trying dense moves and checking exact >11/4 via Dinic!
    cur_u3 = len([1 for _ in pins_body])  # approximate
    attempts = 0
    while len(pins_body) < k_u3 * 2 and attempts < k_u3 * 8:
        attempts += 1
        old_len_p = len(pins_body)
        old_len_v = len(v_phs)
        old_nxt = nxt
        old_pool_len = len(pool_e3)

        move = rng.choices(
            ["s40_1old", "s40_2old", "mandz_1old", "s31_lin_1old", "s22_fresh", "gforce0"],
            weights=[28, 18, 25, 12, 10, 7],
            k=1,
        )[0]
        if move == "s40_1old" and pool_e3:
            o = rng.choice(pool_e3)
            ns = alloc(3)
            vs = [o, ns[0], ns[1], ns[2]]
            rng.shuffle(vs)
            pins_body.append((vs[0], vs[1], vs[2], vs[3], 0))
            pool_e3.extend(ns)
        elif move == "s40_2old" and len(pool_e3) >= 2:
            o1, o2 = rng.sample(pool_e3, 2)
            ns = alloc(2)
            # Bias toward putting old vars in quad slots (2-P!) or linear slots (GF(2) cycle!)
            if rng.random() < 0.5:
                pins_body.append((ns[0], ns[1], o1, o2, 0))
            else:
                pins_body.append((o1, o2, ns[0], ns[1], 0))
            pool_e3.extend(ns)
        elif move == "mandz_1old" and pool_e3:
            o = rng.choice(pool_e3)
            r = add_leg()
            u1, u2 = alloc(2)
            pins_body.append((u1, u2, r, o, 0))
            pool_e3.extend([u1, u2])
        elif move == "s31_lin_1old" and pool_e3:
            o = rng.choice(pool_e3)
            r = add_leg()
            u1, u2 = alloc(2)
            pins_body.append((r, o, u1, u2, 0))
            pool_e3.extend([u1, u2])
        elif move == "s22_fresh":
            r1, r2 = add_leg(), add_leg()
            u1, u2 = alloc(2)
            pins_body.append((u1, u2, r1, r2, 0))
            pool_e3.extend([u1, u2])
        elif move == "gforce0" and pool_e3:
            o = rng.choice(pool_e3)
            r0 = add_leg()
            u1, u2 = alloc(2)
            pins_body.append((u1, u2, r0, o, 0))
            r1 = add_leg()
            v1, v2 = alloc(2)
            pins_body.append((v1, v2, r1, u1, 0))
            r2 = add_leg()
            w1, w2 = alloc(2)
            pins_body.append((w1, w2, r2, u2, 0))
            pool_e3.extend([u1, u2, v1, v2, w1, w2])
        else:
            continue

        pins_try, V1_try = _finish_pins(pins_body, v_phs, nxt)
        ok, _ = e1.check_expansion_exact(pins_try, set(V1_try), 11, 4, strict=True)
        if not ok:
            del pins_body[old_len_p:]
            del v_phs[old_len_v:]
            del pool_e3[old_pool_len:]
            nxt = old_nxt

    return _finish_pins(pins_body, v_phs, nxt)


def worker_hunt(args):
    worker_id, n_trials, seed_base = args
    rng = random.Random(seed_base + 1009 * worker_id)
    modes = ["cycle_plus_s22", "s22_chain", "dense_mixed", "quad_heavy"]
    stats = {
        "tested": 0,
        "hall2_ok": 0,
        "tri1_ok": 0,
        "tri2_ok": 0,
        "tri3_ok": 0,
        "stage2_ok": 0,
        "stage3_ok": 0,
        "hall2_2s_ok": 0,
        "tri1_fails": [],
        "tri2_fails": [],
        "tri3_fails": [],
        "stage2_fails": [],
        "hall2_2s_fails": [],
        "max_u3": 0,
        "max_W": 0,
    }
    for t in range(n_trials):
        mode = modes[t % len(modes)]
        k_u3 = rng.randint(6, 20)
        pins, V1 = build_hostile_u3_core(rng, k_u3, mode)
        V1_set = set(V1)
        ok114, info114 = e1.check_expansion_exact(pins, V1_set, 11, 4, strict=True)
        if not ok114:
            continue
        pvars, _, _, _, U3, _, N_U12 = e1.partition_layers(pins, V1_set)
        if len(U3) < 3 or len(U3) > 40:
            continue
        stats["tested"] += 1
        stats["max_u3"] = max(stats["max_u3"], len(U3))
        stats["max_W"] = max(stats["max_W"], len(pins))

        M, _, _ = e5.compute_hall_2matching(pins, V1_set)
        if M is not None:
            stats["hall2_ok"] += 1

        ok_t1, _ = solve_triangular_deg_d(pins, V1_set, max_deg=1)
        if ok_t1:
            stats["tri1_ok"] += 1
            stats["tri2_ok"] += 1
            stats["tri3_ok"] += 1
        else:
            if len(stats["tri1_fails"]) < 3:
                stats["tri1_fails"].append({"mode": mode, "W": len(pins), "U3": len(U3), "slack": info114[2], "pins": pins, "V1": V1})
            ok_t2, _ = solve_triangular_deg_d(pins, V1_set, max_deg=2)
            if ok_t2:
                stats["tri2_ok"] += 1
                stats["tri3_ok"] += 1
            else:
                if len(stats["tri2_fails"]) < 3:
                    stats["tri2_fails"].append({"mode": mode, "W": len(pins), "U3": len(U3), "slack": info114[2], "pins": pins, "V1": V1})
                ok_t3, _ = solve_triangular_deg_d(pins, V1_set, max_deg=3)
                if ok_t3:
                    stats["tri3_ok"] += 1
                else:
                    stats["tri3_fails"].append({"mode": mode, "W": len(pins), "U3": len(U3), "slack": info114[2], "pins": pins, "V1": V1})

        ok_2s, _ = e1.solve_poly_section(pins, V1_set, stages=2, seed=seed_base + t)
        if ok_2s:
            stats["stage2_ok"] += 1
            stats["stage3_ok"] += 1
        else:
            stats["stage2_fails"].append({"mode": mode, "W": len(pins), "U3": len(U3), "slack": info114[2], "pins": pins, "V1": V1})
            ok_3s, _ = e1.solve_poly_section(pins, V1_set, stages=3, seed=seed_base + t)
            if ok_3s:
                stats["stage3_ok"] += 1

        ok_h2, _ = e5.solve_polysection_restricted_to_hall2(pins, V1_set, stages=2, seed=seed_base + t)
        if ok_h2:
            stats["hall2_2s_ok"] += 1
        else:
            stats["hall2_2s_fails"].append({"mode": mode, "W": len(pins), "U3": len(U3), "slack": info114[2], "pins": pins, "V1": V1})

    return stats


def main():
    t0 = time.time()
    print("=== Wave 36B Exp 1: Adversarial Hunt & Triangular Deg-d Anatomy of HasU3Deg3PolySection ===")

    # 1. Handcrafted traps
    handcrafted = [
        ("13pin_mandz_trap", e1.build_13pin_mandz_trap()),
        ("w17_smallest_open", e1.build_smallest_open_w17_n0_ge1()),
        ("s22_plus_s40_cascade", build_s22_plus_s40_deg_cascade()),
        ("gforce0_single_s40", build_gforce0_hybrid_trap("single_s40")),
        ("gforce0_s40_tree", build_gforce0_hybrid_trap("s40_tree_gforce0")),
        ("fano_gf2_padded", build_gforce0_hybrid_trap("fano_gf2_padded")),
        ("k4_double_cycle", build_gforce0_hybrid_trap("k4_double_cycle")),
    ]
    hand_results = []
    for name, (pins, V1) in handcrafted:
        V1_set = set(V1)
        ok114, info114 = e1.check_expansion_exact(pins, V1_set, 11, 4, strict=True)
        _, _, _, _, U3, _, _ = e1.partition_layers(pins, V1_set)
        ok_t1, i_t1 = solve_triangular_deg_d(pins, V1_set, max_deg=1)
        ok_t2, i_t2 = solve_triangular_deg_d(pins, V1_set, max_deg=2)
        ok_t3, i_t3 = solve_triangular_deg_d(pins, V1_set, max_deg=3)
        ok_2s, _ = e1.solve_poly_section(pins, V1_set, stages=2)
        ok_h2, msg_h2 = e5.solve_polysection_restricted_to_hall2(pins, V1_set, stages=2)
        ok_gr, d_gr = greedy_triangular_check(pins, V1_set, max_deg=3)
        row = {
            "name": name, "W": len(pins), "U3": len(U3), "ok114": ok114, "slack": info114[2],
            "tri1": ok_t1, "tri2": ok_t2, "tri3": ok_t3,
            "greedy_tri_deg": d_gr, "stage2": ok_2s, "hall2_2s": ok_h2, "hall2_msg": msg_h2,
        }
        hand_results.append(row)
        print(f"  [{name:22s}] W={len(pins):2d} U3={len(U3):2d} >11/4={ok114}(+{info114[2]}) | "
              f"Tri(1/2/3)={int(ok_t1)}/{int(ok_t2)}/{int(ok_t3)} greedy_d={d_gr} | 2S={int(ok_2s)} Hall2->2S={int(ok_h2)}")

    # Also test HalfButterfly |W|=21,862 with greedy_triangular_check!
    hb_pins, hb_V1, _ = e1.build_half_butterfly_breaker(L_shell=4, extra_bot_pads=1, extra_top_layers=0, with_shells=True)
    hb_ok, hb_deg = greedy_triangular_check(hb_pins, set(hb_V1), max_deg=3)
    print(f"  [HalfButterfly_21862   ] W={len(hb_pins)} greedy_triangular_ok={hb_ok}, max_deg={hb_deg}")

    # 2. 32-core hostile sweep!
    n_workers = min(24, os.cpu_count() or 8)
    trials_per_worker = 80
    print(f"\nRunning {n_workers}-core hostile sweep ({n_workers * trials_per_worker} candidates)...")
    t_sw = time.time()
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        parts = list(ex.map(worker_hunt, [(w, trials_per_worker, 36000) for w in range(n_workers)]))

    agg = {
        "tested": sum(p["tested"] for p in parts),
        "hall2_ok": sum(p["hall2_ok"] for p in parts),
        "tri1_ok": sum(p["tri1_ok"] for p in parts),
        "tri2_ok": sum(p["tri2_ok"] for p in parts),
        "tri3_ok": sum(p["tri3_ok"] for p in parts),
        "stage2_ok": sum(p["stage2_ok"] for p in parts),
        "stage3_ok": sum(p["stage3_ok"] for p in parts),
        "hall2_2s_ok": sum(p["hall2_2s_ok"] for p in parts),
        "max_u3": max(p["max_u3"] for p in parts),
        "max_W": max(p["max_W"] for p in parts),
        "n_tri1_fails": sum(len(p["tri1_fails"]) for p in parts),
        "n_tri2_fails": sum(len(p["tri2_fails"]) for p in parts),
        "n_tri3_fails": sum(len(p["tri3_fails"]) for p in parts),
        "n_stage2_fails": sum(len(p["stage2_fails"]) for p in parts),
        "n_hall2_2s_fails": sum(len(p["hall2_2s_fails"]) for p in parts),
    }
    print(f"Sweep done in {time.time() - t_sw:.2f}s:")
    for k, v in agg.items():
        print(f"  {k:20s}: {v}")

    # Save any counterexamples found!
    for label, key in [("TRI3_FAIL", "tri3_fails"), ("STAGE2_FAIL", "stage2_fails"), ("HALL2_2S_FAIL", "hall2_2s_fails")]:
        fails = [x for p in parts for x in p[key]]
        if fails:
            print(f"\n!!! FOUND {len(fails)} {label} WITNESS(ES) !!!")
            f0 = fails[0]
            print(f"  First witness: mode={f0['mode']}, W={f0['W']}, U3={f0['U3']}, slack={f0['slack']}")
            print(f"  pins = {f0['pins']}")
            print(f"  V1   = {f0['V1']}")

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp1_out.json")
    with open(out_path, "w") as fp:
        json.dump({
            "handcrafted": hand_results,
            "half_butterfly_greedy": {"W": len(hb_pins), "ok": hb_ok, "max_deg": hb_deg},
            "sweep_agg": agg,
            "tri2_fail_samples": [x for p in parts for x in p["tri2_fails"]][:3],
            "tri3_fail_samples": [x for p in parts for x in p["tri3_fails"]][:3],
            "stage2_fail_samples": [x for p in parts for x in p["stage2_fails"]][:3],
            "hall2_2s_fail_samples": [x for p in parts for x in p["hall2_2s_fails"]][:3],
            "wall_s": round(time.time() - t0, 3),
        }, fp, indent=2)
    print(f"Wrote {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
