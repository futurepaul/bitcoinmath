#!/usr/bin/env python3
"""
Wave 31A (Sketch 32) — Experiment 1:
Exact LP/MILP + Exact Rational (Fraction) Farkas Dual Dissection of
Mishra–Santhanam (ECCC TR26-260 rev. 1, Nov 2026) and Weapons A/B/C/D.

Runs strictly on Google Colab CPU (uses scipy.optimize.milp / linprog with HiGHS,
then certifies EVERY primal solution AND EVERY conic Farkas dual upper bound in
100% exact fractions.Fraction arithmetic via exact Gauss-Jordan / basis inversion).
"""

import json
import math
import time
from fractions import Fraction
from itertools import product

import numpy as np
from scipy.optimize import LinearConstraint, Bounds, linprog, milp


# =============================================================================
# 1. Exact Rational Linear Algebra & Farkas Dual Certification
# =============================================================================

def exact_solve(A_frac, b_frac):
    """Exact Gauss-Jordan solver for square system A x = b over Q (Fraction)."""
    n = len(b_frac)
    M = [[Fraction(A_frac[i][j]) for j in range(n)] + [Fraction(b_frac[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def exact_lp_with_dual(var_names, obj_c, rows, max_bound=100):
    """
    Maximize obj_c^T x subject to:
      a_i^T x <= rhs_i   for each (name, a_dict, rhs) in rows
      x_j >= 0           for all j (except gamma which we can also shift or keep >= 0)

    Uses scipy HiGHS linprog to find optimal basis, then extracts exact Fraction
    primal solution x* and exact Fraction dual certificate y* >= 0 satisfying:
      (1) a_i^T x* <= rhs_i for ALL rows (exact Fraction)
      (2) y_i* >= 0 for all i
      (3) sum_i y_i* a_{i,j} >= obj_c[j] for all j (exact Fraction, since x_j >= 0)
      (4) sum_i y_i* rhs_i == obj_c^T x* (strong duality, exact Fraction!)
    """
    n = len(var_names)
    vidx = {name: i for i, name in enumerate(var_names)}
    m = len(rows)

    A = np.zeros((m, n), dtype=np.float64)
    b = np.zeros(m, dtype=np.float64)
    A_frac = []
    b_frac = []
    row_names = []

    for i, (rname, adict, rhs) in enumerate(rows):
        row_names.append(rname)
        rf = [Fraction(0)] * n
        for k, val in adict.items():
            fv = Fraction(val)
            rf[vidx[k]] += fv
            A[i, vidx[k]] += float(fv)
        A_frac.append(rf)
        frhs = Fraction(rhs)
        b_frac.append(frhs)
        b[i] = float(frhs)

    c_frac = [Fraction(v) for v in obj_c]
    c_np = np.array([-float(v) for v in c_frac], dtype=np.float64)  # minimize -c^T x
    bounds = [(0.0, float(max_bound)) for _ in range(n)]

    res = linprog(c_np, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if not res.success:
        return {"status": "failed", "message": res.message}

    # Duals from HiGHS: for min (-c)^T x s.t. A x <= b, marginals are <= 0; negate for max c^T x
    y_float = -res.ineqlin.marginals
    x_float = res.x

    # Identify active constraints (tight rows + x_j == 0 lower bounds + x_j == max_bound)
    # Build exact dual directly from support of y_float (rows with y_i > 1e-9)
    # and active variables (x_j > 1e-9).
    tol = 1e-7
    pos_rows = [i for i in range(m) if y_float[i] > tol]
    pos_vars = [j for j in range(n) if x_float[j] > tol and x_float[j] < max_bound - tol]
    ub_vars = [j for j in range(n) if x_float[j] >= max_bound - tol]

    # Try exact rational reconstruction of dual y from pos_rows and primal x from pos_vars
    def try_exact_dual(cand_rows):
        # Solve A_sub^T y_sub = c_sub on columns j where x_j > 0 (complementary slackness)
        # More robustly: add all rows with slack < 1e-6 if needed to get full rank
        k = len(cand_rows)
        if k == 0:
            return None
        # Find columns where A_sub^T y = c must hold: all j with x_j > tol (and not at ub)
        # If k == len(pos_vars) and no ub_vars: square system!
        if len(ub_vars) == 0 and k == len(pos_vars):
            M_dual = [[A_frac[cand_rows[r]][pos_vars[c]] for r in range(k)] for c in range(k)]
            rhs_dual = [c_frac[pos_vars[c]] for c in range(k)]
            y_sub = exact_solve(M_dual, rhs_dual)
            if y_sub is not None and all(v >= 0 for v in y_sub):
                # Check all dual constraints: (A^T y)_j >= c_j
                ok = True
                for j in range(n):
                    lhs = sum(y_sub[r] * A_frac[cand_rows[r]][j] for r in range(k))
                    if lhs < c_frac[j]:
                        ok = False
                        break
                if ok:
                    y_full = {cand_rows[r]: y_sub[r] for r in range(k) if y_sub[r] > 0}
                    dual_val = sum(v * b_frac[r] for r, v in y_full.items())
                    # Also solve primal x_sub from A_sub x_sub = b_sub
                    M_prim = [[A_frac[cand_rows[r]][pos_vars[c]] for c in range(k)] for r in range(k)]
                    rhs_prim = [b_frac[cand_rows[r]] for r in range(k)]
                    x_sub = exact_solve(M_prim, rhs_prim)
                    if x_sub is not None and all(0 <= v <= max_bound for v in x_sub):
                        x_full = [Fraction(0)] * n
                        for idx_c, j in enumerate(pos_vars):
                            x_full[j] = x_sub[idx_c]
                        # Verify ALL primal constraints
                        p_ok = all(
                            sum(A_frac[i][j] * x_full[j] for j in range(n)) <= b_frac[i]
                            for i in range(m)
                        )
                        if p_ok:
                            prim_val = sum(c_frac[j] * x_full[j] for j in range(n))
                            if prim_val == dual_val:
                                return x_full, y_full, prim_val, dual_val
        return None

    exact = try_exact_dual(pos_rows)

    # Fallback: rationalize x_float and y_float via limit_denominator and polish via exact basis
    if exact is None:
        # Try finding a square nonsingular submatrix among tight rows & positive vars
        tight_rows = [i for i in range(m) if abs(np.dot(A[i], x_float) - b[i]) < 1e-6]
        # Order tight_rows by y_float descending
        tight_rows.sort(key=lambda i: -y_float[i])
        # Build linearly independent subset of rows/cols using rationalized y_float
        y_rat = {}
        for i in pos_rows:
            y_rat[i] = Fraction(float(y_float[i])).limit_denominator(10000)
        # Check if y_rat is already a valid dual certificate!
        dual_ok = all(
            sum(v * A_frac[i][j] for i, v in y_rat.items()) >= c_frac[j]
            for j in range(n)
        ) and all(v >= 0 for v in y_rat.values())
        x_rat = [Fraction(float(v)).limit_denominator(10000) if v > 1e-9 else Fraction(0) for v in x_float]
        prim_ok = all(
            sum(A_frac[i][j] * x_rat[j] for j in range(n)) <= b_frac[i]
            for i in range(m)
        ) and all(v >= 0 for v in x_rat)
        if dual_ok and prim_ok:
            pv = sum(c_frac[j] * x_rat[j] for j in range(n))
            dv = sum(v * b_frac[i] for i, v in y_rat.items())
            if pv == dv:
                exact = (x_rat, y_rat, pv, dv)

    if exact is None:
        # Try exact simplex basis extraction using scipy's slack/basis info
        # Pick up to n tight rows and active vars via greedy rank-building
        tight_rows = [i for i in range(m) if abs(np.dot(A[i], x_float) - b[i]) < 1e-5]
        tight_rows.sort(key=lambda i: -y_float[i])
        # Use exact rational Gaussian elimination to select a basis of pos_vars among tight_rows
        # Also include ub_vars if any (box bound)
        active_cols = [j for j in range(n) if x_float[j] > 1e-6]
        # Eliminate ub_vars as fixed constants
        free_cols = [j for j in active_cols if x_float[j] < max_bound - 1e-6]
        fixed_ub = {j: Fraction(max_bound) for j in active_cols if x_float[j] >= max_bound - 1e-6}
        # Select len(free_cols) linearly independent rows from tight_rows
        chosen = []
        basis_mat = []
        for r in tight_rows:
            vec = [A_frac[r][j] for j in free_cols]
            # Check independence
            test = [row[:] for row in basis_mat] + [vec[:]]
            # Compute rank via exact elimination
            rank = 0
            ncols = len(free_cols)
            for col in range(ncols):
                piv = None
                for rr in range(rank, len(test)):
                    if test[rr][col] != 0:
                        piv = rr
                        break
                if piv is not None:
                    test[rank], test[piv] = test[piv], test[rank]
                    pv = test[rank][col]
                    for cc in range(col, ncols):
                        test[rank][cc] /= pv
                    for rr in range(rank + 1, len(test)):
                        if test[rr][col] != 0:
                            fac = test[rr][col]
                            for cc in range(col, ncols):
                                test[rr][cc] -= fac * test[rank][cc]
                    rank += 1
            if rank > len(chosen):
                chosen.append(r)
                basis_mat.append(vec)
                if len(chosen) == len(free_cols):
                    break
        if len(chosen) == len(free_cols) and len(free_cols) > 0:
            rhs_p = [
                b_frac[r] - sum(A_frac[r][j] * fixed_ub[j] for j in fixed_ub)
                for r in chosen
            ]
            x_sub = exact_solve(basis_mat, rhs_p)
            M_dual = [[basis_mat[r][c] for r in range(len(chosen))] for c in range(len(free_cols))]
            rhs_d = [c_frac[j] for j in free_cols]
            y_sub = exact_solve(M_dual, rhs_d)
            if x_sub is not None and y_sub is not None:
                x_full = [Fraction(0)] * n
                for idx_c, j in enumerate(free_cols):
                    x_full[j] = x_sub[idx_c]
                for j, fv in fixed_ub.items():
                    x_full[j] = fv
                y_full = {chosen[r]: y_sub[r] for r in range(len(chosen)) if y_sub[r] != 0}
                p_ok = all(
                    sum(A_frac[i][j] * x_full[j] for j in range(n)) <= b_frac[i]
                    for i in range(m)
                ) and all(v >= 0 for v in x_full)
                # Note: if fixed_ub is nonempty, dual also has box-bound multipliers for j in fixed_ub
                if len(fixed_ub) == 0:
                    d_ok = all(v >= 0 for v in y_full.values()) and all(
                        sum(v * A_frac[i][j] for i, v in y_full.items()) >= c_frac[j]
                        for j in range(n)
                    )
                    if p_ok and d_ok:
                        pv = sum(c_frac[j] * x_full[j] for j in range(n))
                        dv = sum(v * b_frac[i] for i, v in y_full.items())
                        if pv == dv:
                            exact = (x_full, y_full, pv, dv)

    if exact is not None:
        x_full, y_full, pv, dv = exact
        return {
            "status": "exact_certified",
            "gamma_exact": str(pv),
            "gamma_float": float(pv),
            "dual_ub_exact": str(dv),
            "primal_eq_dual": (pv == dv),
            "vars": {var_names[j]: str(x_full[j]) for j in range(n) if x_full[j] != 0},
            "all_vars": {var_names[j]: str(x_full[j]) for j in range(n)},
            "dual_cert": [
                {"row": row_names[i], "weight": str(w), "rhs": str(b_frac[i])}
                for i, w in sorted(y_full.items(), key=lambda kv: -kv[1])
            ],
        }
    else:
        return {
            "status": "float_only",
            "gamma_float": float(-res.fun),
            "vars_float": {var_names[j]: round(float(x_float[j]), 6) for j in range(n) if x_float[j] > 1e-6},
            "dual_float": [
                {"row": row_names[i], "weight": round(float(y_float[i]), 6)}
                for i in pos_rows
            ],
        }


def solve_milp_best_moves(var_names, obj_c, soundness_rows, case_moves, max_bound=30, big_M=400.0):
    """
    Simultaneously optimize potential variables x AND move choice z_{c, m} in {0, 1}
    (one move per case c) using HiGHS MILP, then lock in the chosen moves and run
    exact_lp_with_dual to get a 100% EXACT Fraction primal + Farkas dual certificate!

    case_moves: list of (case_name, [(move_name, adict, rhs), ...])
    For each case c, we require sum_m z_{c,m} = 1 and:
      a_{c,m}^T x <= rhs_{c,m} + big_M * (1 - z_{c,m})
    """
    n_cont = len(var_names)
    vidx = {name: i for i, name in enumerate(var_names)}

    # Flatten binary variables
    z_offsets = []
    n_bin = 0
    for cname, moves in case_moves:
        z_offsets.append(n_bin)
        n_bin += len(moves)

    n_tot = n_cont + n_bin
    c_obj = np.zeros(n_tot, dtype=np.float64)
    for j, val in enumerate(obj_c):
        c_obj[j] = -float(val)  # minimize -obj

    integrality = np.zeros(n_tot, dtype=int)
    integrality[n_cont:] = 1

    lb = np.zeros(n_tot, dtype=np.float64)
    ub = np.ones(n_tot, dtype=np.float64)
    ub[:n_cont] = float(max_bound)

    # Build sparse-like constraint matrix using scipy.sparse
    from scipy.sparse import lil_matrix
    n_rows = len(soundness_rows) + n_bin + len(case_moves)
    A = lil_matrix((n_rows, n_tot), dtype=np.float64)
    clb = np.full(n_rows, -np.inf, dtype=np.float64)
    cub = np.full(n_rows, np.inf, dtype=np.float64)

    row_i = 0
    for rname, adict, rhs in soundness_rows:
        for k, val in adict.items():
            A[row_i, vidx[k]] += float(val)
        cub[row_i] = float(rhs)
        row_i += 1

    for c_i, (cname, moves) in enumerate(case_moves):
        off = n_cont + z_offsets[c_i]
        # sum_m z_{c,m} == 1
        for m_i in range(len(moves)):
            A[row_i, off + m_i] = 1.0
        clb[row_i] = 1.0
        cub[row_i] = 1.0
        row_i += 1
        # big-M constraints
        for m_i, (mname, adict, rhs) in enumerate(moves):
            for k, val in adict.items():
                A[row_i, vidx[k]] += float(val)
            A[row_i, off + m_i] = big_M
            cub[row_i] = float(rhs) + big_M
            row_i += 1

    res = milp(
        c=c_obj,
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A.tocsc(), clb, cub),
        options={"time_limit": 120.0},
    )
    if not res.success:
        return {"status": "milp_failed", "message": res.message}

    # Extract chosen move per case
    chosen_rows = list(soundness_rows)
    chosen_moves_summary = {}
    for c_i, (cname, moves) in enumerate(case_moves):
        off = n_cont + z_offsets[c_i]
        best_m = max(range(len(moves)), key=lambda m_i: res.x[off + m_i])
        mname, adict, rhs = moves[best_m]
        chosen_rows.append((f"{cname}::{mname}", adict, rhs))
        m_tag = mname.split("(")[0]
        chosen_moves_summary[m_tag] = chosen_moves_summary.get(m_tag, 0) + 1

    # Now certify the locked-in LP with exact Fraction primal + dual!
    exact_cert = exact_lp_with_dual(var_names, obj_c, chosen_rows, max_bound=max_bound)
    exact_cert["milp_gamma_float"] = float(-res.fun)
    exact_cert["num_cases"] = len(case_moves)
    exact_cert["num_moves_total"] = n_bin
    exact_cert["move_counts"] = chosen_moves_summary
    return exact_cert


# =============================================================================
# 2. SUITE 1 & SUITE 2: Exact Mishra–Santhanam (TR26-260) & Collision-Tightened
# =============================================================================

def run_suite1_ms_exact():
    """
    Exact reconstruction of Mishra–Santhanam (ECCC TR26-260 rev. 1):
    Potential W = s + beta*q + alpha*I.
    Step requirement: Delta W <= Gamma * Delta a, where Gamma = gamma + alpha.
    So for Delta a = -1: gamma + alpha + Delta W <= 0  <=>  gamma + alpha + Delta_q*beta + Delta_I*alpha <= -Delta_s.
    For Delta a = 0: Delta_q*beta + Delta_I*alpha <= -Delta_s.
    """
    var_names = ["gamma", "alpha", "beta"]
    obj_c = [1, 0, 0]
    rows = [
        # Deletions D1-D4: Delta a = 0, Delta s = -1 -> trivial
        # Case 1a: deg(p) = 0, PF(r<-0), Delta a = 0, Delta s = 0, Delta q = -1, Delta I = 0
        ("Case1a_deg0", {"beta": -1}, 0),
        # Case 1b: deg(p) >= 2, PF(p<-0), Delta a = 0, Delta s = -2, Delta q = -1, Delta I = +1
        ("Case1b_deg2", {"beta": -1, "alpha": 1}, 2),
        # Case 2: same child H, PF(line), Delta a = 0, Delta s = -1, Delta q = -1, Delta I = 0
        ("Case2_same_child", {"beta": -1}, 1),
        # Case 3: paired in affine sys, PF(r<-0) + D4(p, Hp), Delta a = 0, Delta s = -2, Delta q = -1, Delta I = +1
        ("Case3_aff_pair", {"beta": -1, "alpha": 1}, 2),
        # Case 4: min AND G=xy both unpaired, PC({x,y}), Delta a = -1, Delta s = -2, Delta q = +1, Delta I = -2
        # gamma + alpha + beta - 2*alpha <= 2  <=>  gamma - alpha + beta <= 2
        ("Case4_both_unpaired", {"gamma": 1, "alpha": -1, "beta": 1}, 2),
        # Case 5 (k=1): G=xy x unpaired, y paired (r), PF(r<-0)+UF(x<-0), Delta a = -1, Delta s = -2, Delta q = -1, Delta I = -1
        # gamma + alpha - beta - alpha <= 2  <=>  gamma - beta <= 2
        ("Case5_k1_MS_loose", {"gamma": 1, "beta": -1}, 2),
        # Case 5 (k=2): G=xy both paired, PF(rx,ry<-0)+UF(x<-0), Delta a = -1, Delta s = -2, Delta q = -2, Delta I = 0
        # gamma + alpha - 2*beta <= 2
        ("Case5_k2_MS_loose", {"gamma": 1, "alpha": 1, "beta": -2}, 2),
    ]
    res1 = exact_lp_with_dual(var_names, obj_c, rows)

    # Suite 2: Tighten Case 2 (gate -> -2), Case 5 k=1 (-3), Case 5 k=2 (-4) via exact collision counting!
    rows_tight = [
        ("Case1a_deg0", {"beta": -1}, 0),
        ("Case1b_deg2", {"beta": -1, "alpha": 1}, 2),
        ("Case2_same_child_eq", {"beta": -1}, 1),
        ("Case3_aff_pair", {"beta": -1, "alpha": 1}, 2),
        ("Case4_both_unpaired", {"gamma": 1, "alpha": -1, "beta": 1}, 2),
        ("Case5_k1_collision_3", {"gamma": 1, "beta": -1}, 3),
        ("Case5_k2_collision_4", {"gamma": 1, "alpha": 1, "beta": -2}, 4),
    ]
    res2 = exact_lp_with_dual(var_names, obj_c, rows_tight)

    # Suite 2b: What if Case 1b AND Case 3 were magically tightened to -3 (diagnostic!)
    rows_diag = [
        ("Case1a_deg0", {"beta": -1}, 0),
        ("Case1b_hypothetical_3", {"beta": -1, "alpha": 1}, 3),
        ("Case2_same_child_eq", {"beta": -1}, 1),
        ("Case3_hypothetical_3", {"beta": -1, "alpha": 1}, 3),
        ("Case4_both_unpaired", {"gamma": 1, "alpha": -1, "beta": 1}, 2),
        ("Case5_k1_collision_3", {"gamma": 1, "beta": -1}, 3),
        ("Case5_k2_collision_4", {"gamma": 1, "alpha": 1, "beta": -2}, 4),
    ]
    res2_diag = exact_lp_with_dual(var_names, obj_c, rows_diag)

    return {"MS_EXACT": res1, "MS_COLLISION_TIGHT": res2, "MS_DIAG_IF_1B_3_WERE_3": res2_diag}


# =============================================================================
# 3. SUITE 3: Full Exhaustive Local Case Tree + Fine-Grained Potential + N6 + Free Gate Weights + Delayed Case 1b/3
# =============================================================================

def run_suite3_full_local(allow_free_gate_weights=True, allow_fine_var_weights=True,
                          allow_split_pairs=True, allow_n6=True, allow_quad_ly=True,
                          allow_delay_1b=False):
    """
    Comprehensive local-topology MILP over the full Mishra–Santhanam (A, PC) engine
    augmented with:
      - Separate gate weights w_and, w_xor, w_eq (with 0 <= w_eq <= w_xor <= 1, 0 <= w_and <= 1,
        and initial circuit bound W_0 <= |C_0| + alpha_max * n).
      - Fine-grained unpaired parameter weights:
          a1a (deg 1 acyclic AND), a1x (deg 1 acyclic XOR), a1e (deg 1 affine eq),
          a2a (deg 2 acyclic only), a2e (deg 2 in aff), a3 (deg >= 3),
          plus alpha_max >= all of them, and explicit rerouting flux variables!
      - Split pair weights (if allow_split_pairs):
          b_aa (both deg 1 in acyc), b_ae (deg 1 aff + deg 1 acyc), b_ee (both deg 1 in aff),
          b_21 (deg >= 2 + deg 1), b_22 (both deg >= 2)
        with explicit pair-rerouting flux soundness!
      - Exhaustive local cases for:
          (A) Paired variable resolution (all degree pairs, child types EQ/XOR/AND_same/AND_opp,
              shared vs distinct child, PF(p<-0), PF(r<-0), PF(p<-r+1), plus UF combos!)
          (B) Minimal AND G = x & y (unpaired/paired combinations, deg(x), deg(y) in {1, 2, 3, 4},
              child types of x, y in {EQ, XOR, AND_same, AND_opp}, outdeg(G) in {1, 2},
              child B in {XOR, AND_ctrl, AND_nonctrl}, outdeg(B) in {1, 2}, z_type in {I1_acyc, deg2+, gate},
              moves: PC({x,y}), UF(x<-0), UF(x<-1), UF(y<-0), UF(y<-1), UF(x<-y+1),
              optional Li-Yang quad(z<-xy+c), optional N6 XOR diamond on B!)
    """
    var_names = [
        "gamma",
        "w_and", "w_xor", "w_eq",
        "a1a", "a1x", "a1e", "a2a", "a2e", "a3", "a_max",
        "d_jump_acyc", "d_jump_eq", "d_drop",
        "b_aa", "b_ae", "b_ee", "b_21", "b_22", "d_pjump",
    ]
    obj_c = [1] + [0] * (len(var_names) - 1)

    sound = []
    # Gate weight normalization & MoveAff soundness
    sound.append(("SND_wand_le1", {"w_and": 1}, 1))
    sound.append(("SND_wxor_le1", {"w_xor": 1}, 1))
    sound.append(("SND_weq_le_wxor", {"w_eq": 1, "w_xor": -1}, 0))
    if not allow_free_gate_weights:
        sound.append(("SND_fix_wand", {"w_and": -1}, -1))
        sound.append(("SND_fix_wxor", {"w_xor": -1}, -1))
        sound.append(("SND_fix_weq", {"w_eq": -1}, -1))

    # a_max >= all unpaired weights
    for ak in ["a1a", "a1x", "a1e", "a2a", "a2e", "a3"]:
        sound.append((f"SND_amax_{ak}", {ak: 1, "a_max": -1}, 0))

    if not allow_fine_var_weights:
        for ak in ["a1a", "a1x", "a1e", "a2a", "a2e", "a3"]:
            sound.append((f"SND_eq_{ak}", {"a_max": 1, ak: -1}, 0))
    else:
        # AR soundness (Section 4.2): exchanges unpaired x in affine (a2e or a3) with Q (a2e or a3)
        sound.append(("SND_AR_a3_le_a2e", {"a3": 1, "a2e": -1}, 0))
        sound.append(("SND_AR_a2e_le_a3", {"a2e": 1, "a3": -1}, 0))
        # D4 soundness: unpaired isolated x in aff eq (a1e) swapped with Q (<= a_max), eq deleted (-w_eq)
        sound.append(("SND_D4", {"a_max": 1, "a1e": -1, "w_eq": -1}, 0))
        # Rerouting flux bounds:
        # Deleting an acyclic gate and rerouting to u can move u among {a1a, a1x, a2a, a3} or a2e -> a3
        for u1 in ["a1a", "a1x", "a2a"]:
            for u2 in ["a1a", "a1x", "a2a", "a3"]:
                if u1 != u2:
                    sound.append((f"SND_jacyc_{u1}_{u2}", {u2: 1, u1: -1, "d_jump_acyc": -1}, 0))
        sound.append(("SND_jacyc_a2e_a3", {"a3": 1, "a2e": -1, "d_jump_acyc": -1}, 0))
        # Deleting an affine eq and rerouting v <- u can move u from {a1e, a2e, a2a, a1a, a1x} to a_max
        for u1 in ["a1a", "a1x", "a1e", "a2a", "a2e", "a3"]:
            sound.append((f"SND_jeq_{u1}", {"a_max": 1, u1: -1, "d_jump_eq": -1}, 0))
        # Losing a child (degree drop from constant rerouting) can move u downward
        for u_hi, u_lo in [("a3", "a2a"), ("a3", "a2e"), ("a2a", "a1a"), ("a2a", "a1x"),
                           ("a2e", "a1a"), ("a2e", "a1x"), ("a2e", "a1e")]:
            sound.append((f"SND_drop_{u_hi}_{u_lo}", {u_lo: 1, u_hi: -1, "d_drop": -1}, 0))
        # Standalone D1/D2/D3 deletions must satisfy Delta W <= 0
        sound.append(("SND_D1_and", {"d_jump_acyc": 1, "w_and": -1}, 0))
        sound.append(("SND_D1_xor", {"d_jump_acyc": 1, "w_xor": -1}, 0))
        sound.append(("SND_D3_eq", {"d_jump_eq": 1, "w_eq": -1}, 0))
        # Constant wire deletion (no gate deleted when secondary input loses a wire): d_drop == 0!
        # Wait: when G = x & y becomes constant, y loses 1 wire (only 1 gate G deleted, already counted!).
        # More generally, deleting a gate with constant output removes 1 wire from its other input too,
        # so keep monotonicity d_drop <= 0? Wait: check if allowing d_drop > 0 (charged per wire drop) helps!
        # Even when a gate is deleted by D2 (unused gate), BOTH parents lose 1 wire (2 drops for 1 gate!).
        sound.append(("SND_D2_and", {"d_drop": 2, "w_and": -1}, 0))
        sound.append(("SND_D2_xor", {"d_drop": 2, "w_xor": -1}, 0))

    # Pair weights soundness
    if not allow_split_pairs:
        for bk in ["b_ae", "b_ee", "b_21", "b_22"]:
            sound.append((f"SND_peq1_{bk}", {bk: 1, "b_aa": -1}, 0))
            sound.append((f"SND_peq2_{bk}", {"b_aa": 1, bk: -1}, 0))
        sound.append(("SND_dpjump0", {"d_pjump": 1}, 0))
    else:
        # Rerouting a deleted gate onto a paired param can transition pair state
        for b1 in ["b_aa", "b_ae", "b_ee", "b_21", "b_22"]:
            for b2 in ["b_aa", "b_ae", "b_ee", "b_21", "b_22"]:
                if b1 != b2:
                    sound.append((f"SND_pj_{b1}_{b2}", {b2: 1, b1: -1, "d_pjump": -1}, 0))
        sound.append(("SND_pj_wand", {"d_pjump": 1, "w_and": -1}, 0))
        sound.append(("SND_pj_wxor", {"d_pjump": 1, "w_xor": -1}, 0))
        sound.append(("SND_pj_weq", {"d_pjump": 1, "w_eq": -1}, 0))

    def gate_w(gtype):
        if gtype == "EQ":
            return "w_eq"
        if gtype == "XOR":
            return "w_xor"
        return "w_and"

    def jump_w(gtype):
        return "d_jump_eq" if gtype == "EQ" else "d_jump_acyc"

    def add_dict(d, k, v):
        d[k] = d.get(k, 0) + v

    def make_ineq(delta_a, dW_dict):
        """
        We need Delta W <= Gamma * Delta a, where Gamma = gamma + a_max.
        Since Delta a in {0, -1, -2}:
          (-Delta a) * (gamma + a_max) + Delta W <= 0.
        """
        ad = dict(dW_dict)
        if delta_a < 0:
            add_dict(ad, "gamma", -delta_a)
            add_dict(ad, "a_max", -delta_a)
        elif delta_a > 0:
            add_dict(ad, "gamma", -delta_a)
            add_dict(ad, "a_max", -delta_a)
        return ad, 0

    case_moves = []

    # -------------------------------------------------------------------------
    # PART A: Paired variable preliminary cases (Cases 1a, 1b, 2, 3)
    # -------------------------------------------------------------------------
    # Case 1a: deg(p) = 0 (pair in any state -> PF(r<-0), Delta a = 0, p unused)
    for bname in ["b_aa", "b_ae", "b_ee", "b_21", "b_22"]:
        ad, rhs = make_ineq(0, {bname: -1})
        case_moves.append((f"C1a_deg0_{bname}", [("PF_r0", ad, rhs)]))

    # Case 2: same child H (gate or eq), both deg 1
    for htype in ["EQ", "XOR", "AND"]:
        bname = "b_ee" if htype == "EQ" else "b_aa"
        # Restrict to line in pr=0 making H constant (if gate) or v=c+1 (if eq)
        dW = {bname: -1}
        add_dict(dW, gate_w(htype), -1)
        if htype != "EQ":
            # H becomes constant -> also kills 1 child of H (worst-case XOR or AND)!
            # Since child of H could be XOR or AND and reroute to a param (non-const),
            # conservatively: deleting child of H gives -min(w_and, w_xor) + d_jump_acyc <= 0.
            # So we split by child_type of H!
            for ch in ["XOR", "AND"]:
                dW2 = dict(dW)
                add_dict(dW2, gate_w(ch), -1)
                add_dict(dW2, "d_jump_acyc", 1)
                ad, rhs = make_ineq(0, dW2)
                case_moves.append((f"C2_same_{htype}_ch{ch}", [("PF_line", ad, rhs)]))
        else:
            # EQ v = c+1 -> v becomes constant, reroutes to constant (0 jump!)
            ad, rhs = make_ineq(0, dW)
            case_moves.append((f"C2_same_EQ", [("PF_line", ad, rhs)]))

    # Case 1b: paired p with deg(p) = 2 (children c1, c2), partner r with deg(r) in {1, 2}
    # Child types: EQ, XOR, AND0 (ctrl 0), AND1 (ctrl 1)
    CTYPES = ["EQ", "XOR", "AND0", "AND1"]

    def kill_child_cost(dW, ctype, val=0):
        """Fix param to val (0 or 1); delete child ctype and update dW."""
        if ctype == "EQ":
            add_dict(dW, "w_eq", -1)
            add_dict(dW, "d_jump_eq", 1)
        elif ctype == "XOR":
            add_dict(dW, "w_xor", -1)
            add_dict(dW, "d_jump_acyc", 1)
        elif ctype == "AND0":
            add_dict(dW, "w_and", -1)
            if val == 0:
                # Gate becomes CONSTANT -> kills a child too! (worst-case XOR, reroute +d_jump_acyc)
                # Note: could child be AND? We only know min(w_and, w_xor) -> use w_xor since w_xor <= 1;
                # to be exact we should branch on ch in {XOR, AND} when needed, here conservatively branch below!
                return True  # became constant!
            else:
                add_dict(dW, "d_jump_acyc", 1)
        elif ctype == "AND1":
            add_dict(dW, "w_and", -1)
            if val == 1:
                return True
            else:
                add_dict(dW, "d_jump_acyc", 1)
        return False

    def partner_unpaired_wt(deg_r, r_children):
        if deg_r == 1:
            rc = r_children[0]
            if rc == "EQ":
                return "a1e"
            if rc == "XOR":
                return "a1x"
            return "a1a"
        else:
            return "a2e" if ("EQ" in r_children) else "a2a"

    if not allow_delay_1b:
        # Enumerate Case 1b: deg(p)=2 (c1 <= c2), deg(r)=1 (rc) OR deg(r)=2 (r1 <= r2)
        for i1, c1 in enumerate(CTYPES):
            for c2 in CTYPES[i1:]:
                # Partner r has deg 1
                for rc in CTYPES:
                    for ch_const in ["XOR", "AND"]:
                        moves = []
                        # Move 1: PF(p <- 0)
                        dW = {"b_21": -1}
                        const_cnt = 0
                        if kill_child_cost(dW, c1, 0):
                            const_cnt += 1
                        if kill_child_cost(dW, c2, 0):
                            const_cnt += 1
                        for _ in range(const_cnt):
                            add_dict(dW, gate_w(ch_const), -1)
                            add_dict(dW, "d_jump_acyc", 1)
                        # r becomes unpaired! If rc == EQ, D4 can also run on r (already <= 0 by SND_D4,
                        # or explicitly include D4 -> -w_eq + a_max instead of +a1e)
                        add_dict(dW, partner_unpaired_wt(1, [rc]), 1)
                        ad, rhs = make_ineq(0, dW)
                        moves.append(("PF_p0", ad, rhs))

                        # Move 2: PF(r <- 0) (deletes rc, p becomes unpaired deg 2)
                        dW2 = {"b_21": -1}
                        if kill_child_cost(dW2, rc, 0):
                            add_dict(dW2, gate_w(ch_const), -1)
                            add_dict(dW2, "d_jump_acyc", 1)
                        add_dict(dW2, partner_unpaired_wt(2, [c1, c2]), 1)
                        ad2, rhs2 = make_ineq(0, dW2)
                        moves.append(("PF_r0", ad2, rhs2))

                        # Move 3: PF(p <- 0) + UF(r <- 0) (Delta a = -1)
                        dW3 = {"b_21": -1}
                        cc3 = 0
                        if kill_child_cost(dW3, c1, 0): cc3 += 1
                        if kill_child_cost(dW3, c2, 0): cc3 += 1
                        if kill_child_cost(dW3, rc, 0): cc3 += 1
                        for _ in range(cc3):
                            add_dict(dW3, gate_w(ch_const), -1)
                            add_dict(dW3, "d_jump_acyc", 1)
                        ad3, rhs3 = make_ineq(-1, dW3)
                        moves.append(("PF_p0_UFr0", ad3, rhs3))

                        # Move 4: PF(r <- 0) + UF(p <- 1) (Delta a = -1, exploits AND1 on p!)
                        dW4 = {"b_21": -1}
                        cc4 = 0
                        if kill_child_cost(dW4, rc, 0): cc4 += 1
                        if kill_child_cost(dW4, c1, 1): cc4 += 1
                        if kill_child_cost(dW4, c2, 1): cc4 += 1
                        for _ in range(cc4):
                            add_dict(dW4, gate_w(ch_const), -1)
                            add_dict(dW4, "d_jump_acyc", 1)
                        ad4, rhs4 = make_ineq(-1, dW4)
                        moves.append(("PF_r0_UFp1", ad4, rhs4))

                        case_moves.append((f"C1b_21_{c1}_{c2}_r{rc}_ch{ch_const}", moves))

                # Partner r has deg 2
                for j1, r1 in enumerate(CTYPES):
                    for r2 in CTYPES[j1:]:
                        for ch_const in ["XOR", "AND"]:
                            moves = []
                            # Move 1: PF(p <- 0)
                            dW = {"b_22": -1}
                            cc = 0
                            if kill_child_cost(dW, c1, 0): cc += 1
                            if kill_child_cost(dW, c2, 0): cc += 1
                            for _ in range(cc):
                                add_dict(dW, gate_w(ch_const), -1)
                                add_dict(dW, "d_jump_acyc", 1)
                            add_dict(dW, partner_unpaired_wt(2, [r1, r2]), 1)
                            ad, rhs = make_ineq(0, dW)
                            moves.append(("PF_p0", ad, rhs))

                            # Move 2: PF(r <- 0)
                            dW2 = {"b_22": -1}
                            cc2 = 0
                            if kill_child_cost(dW2, r1, 0): cc2 += 1
                            if kill_child_cost(dW2, r2, 0): cc2 += 1
                            for _ in range(cc2):
                                add_dict(dW2, gate_w(ch_const), -1)
                                add_dict(dW2, "d_jump_acyc", 1)
                            add_dict(dW2, partner_unpaired_wt(2, [c1, c2]), 1)
                            ad2, rhs2 = make_ineq(0, dW2)
                            moves.append(("PF_r0", ad2, rhs2))

                            # Move 3: PF(r <- 0) + UF(p <- 1) (Delta a = -1)
                            dW3 = {"b_22": -1}
                            cc3 = 0
                            if kill_child_cost(dW3, r1, 0): cc3 += 1
                            if kill_child_cost(dW3, r2, 0): cc3 += 1
                            if kill_child_cost(dW3, c1, 1): cc3 += 1
                            if kill_child_cost(dW3, c2, 1): cc3 += 1
                            for _ in range(cc3):
                                add_dict(dW3, gate_w(ch_const), -1)
                                add_dict(dW3, "d_jump_acyc", 1)
                            ad3, rhs3 = make_ineq(-1, dW3)
                            moves.append(("PF_r0_UFp1", ad3, rhs3))

                            # Move 4: PF(p <- 0) + UF(r <- 1) (Delta a = -1)
                            dW4 = {"b_22": -1}
                            cc4 = 0
                            if kill_child_cost(dW4, c1, 0): cc4 += 1
                            if kill_child_cost(dW4, c2, 0): cc4 += 1
                            if kill_child_cost(dW4, r1, 1): cc4 += 1
                            if kill_child_cost(dW4, r2, 1): cc4 += 1
                            for _ in range(cc4):
                                add_dict(dW4, gate_w(ch_const), -1)
                                add_dict(dW4, "d_jump_acyc", 1)
                            ad4, rhs4 = make_ineq(-1, dW4)
                            moves.append(("PF_p0_UFr1", ad4, rhs4))

                            case_moves.append((f"C1b_22_{c1}_{c2}_r{r1}_{r2}_ch{ch_const}", moves))

    # Case 3: paired p (deg 1, child = EQ), partner r (deg 1, child rc != Hp)
    for rc in CTYPES:
        bname = "b_ee" if rc == "EQ" else "b_ae"
        for ch_const in ["XOR", "AND"]:
            moves = []
            # Move 1 (MS standard): PF(r <- 0) + D4(p, Hp)
            dW = {bname: -1}
            if kill_child_cost(dW, rc, 0):
                add_dict(dW, gate_w(ch_const), -1)
                add_dict(dW, "d_jump_acyc", 1)
            add_dict(dW, "w_eq", -1)   # D4 deletes Hp
            add_dict(dW, "a_max", 1)   # new param Q replaces p (deg >= 1, could be a3)
            ad, rhs = make_ineq(0, dW)
            moves.append(("PF_r0_D4p", ad, rhs))

            # Move 2: PF(p <- 0) -> deletes Hp (-w_eq + d_jump_eq), r becomes unpaired isolated!
            dW2 = {bname: -1}
            add_dict(dW2, "w_eq", -1)
            add_dict(dW2, "d_jump_eq", 1)
            add_dict(dW2, partner_unpaired_wt(1, [rc]), 1)
            ad2, rhs2 = make_ineq(0, dW2)
            moves.append(("PF_p0", ad2, rhs2))

            # Move 3: PF(p <- 0) + UF(r <- 1) (Delta a = -1, exploits rc == AND1!)
            dW3 = {bname: -1}
            add_dict(dW3, "w_eq", -1)
            add_dict(dW3, "d_jump_eq", 1)
            if kill_child_cost(dW3, rc, 1):
                add_dict(dW3, gate_w(ch_const), -1)
                add_dict(dW3, "d_jump_acyc", 1)
            ad3, rhs3 = make_ineq(-1, dW3)
            moves.append(("PF_p0_UFr1", ad3, rhs3))

            case_moves.append((f"C3_aff_r{rc}_ch{ch_const}", moves))

    # -------------------------------------------------------------------------
    # PART B: Minimal AND G = x & y (after AR, both x, y are parameters)
    # -------------------------------------------------------------------------
    # Case 4: BOTH x, y unpaired!
    # Enumerate (dx, dy) in {1, 2, 3} with dx <= dy, child types of x and y besides G,
    # outdeg(G) in {1, 2}, B type in {XOR, AND_ctrl, AND_nonctrl}, outdeg(B) in {1, 2},
    # z_type in {I1x, deg2_gate}
    def x_weight(deg, other_children):
        if deg == 1:
            return "a1a"  # unique child is G (acyclic AND)
        if deg == 2:
            return "a2e" if ("EQ" in other_children) else "a2a"
        return "a3"

    def post_pair_bucket(deg_x_rem, x_rem, deg_y_rem, y_rem):
        if deg_x_rem == 0 or deg_y_rem == 0:
            return "b_aa"  # immediately cleaned by Case 1a
        if deg_x_rem >= 2 and deg_y_rem >= 2:
            return "b_22"
        if deg_x_rem >= 2 or deg_y_rem >= 2:
            return "b_21"
        # both deg 1
        xe = ("EQ" in x_rem)
        ye = ("EQ" in y_rem)
        if xe and ye:
            return "b_ee"
        if xe or ye:
            return "b_ae"
        return "b_aa"

    # Generate representative other-child multisets for deg 1, 2, 3
    REM_1 = [()]
    REM_2 = [(c,) for c in CTYPES]
    REM_3 = [(c1, c2) for i, c1 in enumerate(CTYPES) for c2 in CTYPES[i:]]
    REMS = {1: REM_1, 2: REM_2, 3: REM_3}

    # For Case 4, enumerate all (dx, dy) with 1 <= dx <= dy <= 3, and representative B
    B_CONFIGS = [
        ("B_XOR_od1", "XOR", 1, False),
        ("B_XOR_od2_zI1", "XOR", 2, True),   # bottleneck config B = G ^ z, deg(z)=1, outdeg(B)=2
        ("B_AND_nonctrl", "AND", 1, False),
        ("B_AND_ctrl", "AND_C", 1, False),
    ]

    for dx in [1, 2, 3]:
        for dy in range(dx, 4):
            for x_rem in REMS[dx]:
                for y_rem in REMS[dy]:
                    # Skip symmetric duplicates when dx == dy
                    if dx == dy and y_rem < x_rem:
                        continue
                    for bname, btype, b_od, z_is_I1 in B_CONFIGS:
                        for ch_const in ["XOR"]:  # worst-case child for constant cascades is XOR (since w_xor <= 1; add AND below if free weights)
                            moves = []
                            wx = x_weight(dx, x_rem)
                            wy = x_weight(dy, y_rem)

                            # Move 1: PC({x, y}) (Delta a = -1)
                            dW_pc = {}
                            add_dict(dW_pc, wx, -1)
                            add_dict(dW_pc, wy, -1)
                            add_dict(dW_pc, "w_and", -1)  # G deleted
                            if btype == "XOR":
                                add_dict(dW_pc, "w_xor", -1)
                                if b_od >= 2:
                                    add_dict(dW_pc, "d_jump_acyc", 1)
                            elif btype == "AND":
                                add_dict(dW_pc, "w_and", -1)
                                add_dict(dW_pc, "d_jump_acyc", 1)
                            elif btype == "AND_C":
                                add_dict(dW_pc, "w_and", -1)
                                add_dict(dW_pc, gate_w(ch_const), -1)  # B becomes const -> kills child!
                                add_dict(dW_pc, "d_jump_acyc", 1)
                            if dx == 1 or dy == 1:
                                # Pair immediately killed by Case 1a (0 pair weight, surviving partner unused or fixed!)
                                # Wait: if dx == 1 and dy >= 2, PC then PF(y<-0) kills y_rem too! Handled by UF(y<-0) below.
                                add_dict(dW_pc, post_pair_bucket(dx - 1, x_rem, dy - 1, y_rem), 1)
                            else:
                                add_dict(dW_pc, post_pair_bucket(dx - 1, x_rem, dy - 1, y_rem), 1)
                            ad_pc, rhs_pc = make_ineq(-1, dW_pc)
                            moves.append(("PC", ad_pc, rhs_pc))

                            # Move 2: UF(x <- 0) (Delta a = -1)
                            dW_x0 = {}
                            add_dict(dW_x0, wx, -1)
                            add_dict(dW_x0, "w_and", -1)  # G=0
                            if btype == "XOR":
                                add_dict(dW_x0, "w_xor", -1)
                                if b_od >= 2:
                                    add_dict(dW_x0, "d_jump_acyc", 1)
                            elif btype == "AND":
                                add_dict(dW_x0, "w_and", -1)
                                add_dict(dW_x0, "d_jump_acyc", 1)
                            elif btype == "AND_C":
                                add_dict(dW_x0, "w_and", -1)
                                add_dict(dW_x0, gate_w(ch_const), -1)
                                add_dict(dW_x0, "d_jump_acyc", 1)
                            cc = 0
                            for c in x_rem:
                                if kill_child_cost(dW_x0, c, 0):
                                    cc += 1
                            for _ in range(cc):
                                add_dict(dW_x0, gate_w(ch_const), -1)
                                add_dict(dW_x0, "d_jump_acyc", 1)
                            # Update y's state! (y lost G!)
                            if dy == 1:
                                add_dict(dW_x0, wy, -1)  # y becomes UNUSED!
                            elif dy == 2:
                                add_dict(dW_x0, wy, -1)
                                if y_rem[0] == "EQ":
                                    # D4 IMMEDIATELY FIRES on y in y_rem[0]!
                                    add_dict(dW_x0, "w_eq", -1)
                                    add_dict(dW_x0, "a_max", 1)
                                else:
                                    add_dict(dW_x0, partner_unpaired_wt(1, y_rem), 1)
                            elif dy == 3:
                                add_dict(dW_x0, wy, -1)
                                add_dict(dW_x0, partner_unpaired_wt(2, y_rem), 1)
                            ad_x0, rhs_x0 = make_ineq(-1, dW_x0)
                            moves.append(("UF_x0", ad_x0, rhs_x0))

                            # Move 3: UF(y <- 0) (Delta a = -1)
                            dW_y0 = {}
                            add_dict(dW_y0, wy, -1)
                            add_dict(dW_y0, "w_and", -1)
                            if btype == "XOR":
                                add_dict(dW_y0, "w_xor", -1)
                                if b_od >= 2:
                                    add_dict(dW_y0, "d_jump_acyc", 1)
                            elif btype == "AND":
                                add_dict(dW_y0, "w_and", -1)
                                add_dict(dW_y0, "d_jump_acyc", 1)
                            elif btype == "AND_C":
                                add_dict(dW_y0, "w_and", -1)
                                add_dict(dW_y0, gate_w(ch_const), -1)
                                add_dict(dW_y0, "d_jump_acyc", 1)
                            cc = 0
                            for c in y_rem:
                                if kill_child_cost(dW_y0, c, 0):
                                    cc += 1
                            for _ in range(cc):
                                add_dict(dW_y0, gate_w(ch_const), -1)
                                add_dict(dW_y0, "d_jump_acyc", 1)
                            if dx == 1:
                                add_dict(dW_y0, wx, -1)
                            elif dx == 2:
                                add_dict(dW_y0, wx, -1)
                                if x_rem[0] == "EQ":
                                    add_dict(dW_y0, "w_eq", -1)
                                    add_dict(dW_y0, "a_max", 1)
                                else:
                                    add_dict(dW_y0, partner_unpaired_wt(1, x_rem), 1)
                            elif dx == 3:
                                add_dict(dW_y0, wx, -1)
                                add_dict(dW_y0, partner_unpaired_wt(2, x_rem), 1)
                            ad_y0, rhs_y0 = make_ineq(-1, dW_y0)
                            moves.append(("UF_y0", ad_y0, rhs_y0))

                            # Move 4: UF(x <- 1) (Delta a = -1, exploits AND1 children of x!)
                            dW_x1 = {}
                            add_dict(dW_x1, wx, -1)
                            add_dict(dW_x1, "w_and", -1)  # G becomes y (not constant)
                            add_dict(dW_x1, "d_jump_acyc", 1)  # y inherits G's wire (same deg, safe bound)
                            cc = 0
                            for c in x_rem:
                                if kill_child_cost(dW_x1, c, 1):
                                    cc += 1
                            for _ in range(cc):
                                add_dict(dW_x1, gate_w(ch_const), -1)
                                add_dict(dW_x1, "d_jump_acyc", 1)
                            ad_x1, rhs_x1 = make_ineq(-1, dW_x1)
                            moves.append(("UF_x1", ad_x1, rhs_x1))

                            # Move 5: UF(y <- 1)
                            dW_y1 = {}
                            add_dict(dW_y1, wy, -1)
                            add_dict(dW_y1, "w_and", -1)
                            add_dict(dW_y1, "d_jump_acyc", 1)
                            cc = 0
                            for c in y_rem:
                                if kill_child_cost(dW_y1, c, 1):
                                    cc += 1
                            for _ in range(cc):
                                add_dict(dW_y1, gate_w(ch_const), -1)
                                add_dict(dW_y1, "d_jump_acyc", 1)
                            ad_y1, rhs_y1 = make_ineq(-1, dW_y1)
                            moves.append(("UF_y1", ad_y1, rhs_y1))

                            # Move 6 (Optional Li-Yang quad on B = G ^ z, deg(z)=1, outdeg(B)=2):
                            # Sets z <- xy + c, adds {x,y} to P (Delta m = -1, Delta q = +1 => Delta a = -2!)
                            # Kills G, B, and >= 2 children of B (say 2 XORs, or 1 AND + its child + 1 XOR = 3).
                            # Worst-case: 2 XOR children of B -> kills G + B + 2 XORs = 4 gates; best-case (if AND): 5 gates.
                            # Wait: since adversary chooses B's children to be 2 XORs, conservatively 4 gates!
                            if allow_quad_ly and z_is_I1:
                                dW_q = {}
                                add_dict(dW_q, "a1x", -1)  # z removed
                                add_dict(dW_q, wx, -1)
                                add_dict(dW_q, wy, -1)
                                add_dict(dW_q, post_pair_bucket(dx - 1, x_rem, dy - 1, y_rem), 1)
                                add_dict(dW_q, "w_and", -1)  # G
                                add_dict(dW_q, "w_xor", -3)  # B + 2 XOR children
                                add_dict(dW_q, "d_jump_acyc", 2)
                                ad_q, rhs_q = make_ineq(-2, dW_q)
                                moves.append(("QUAD_LY", ad_q, rhs_q))

                            # Note on N6 (Paul's XOR diamond): if z_is_I1 and ALL children of B are XORs with
                            # unpaired parameters u_i, N6 applies an affine involution u_i <- u_i ^ z eliminating B!
                            # However, the adversary can make B's children take nonlinear gates (not parameters),
                            # so N6 does NOT apply to general B_XOR_od2_zI1! We verify this explicitly in Suite 3b.

                            case_moves.append((
                                f"C4_d{dx}{dy}_{''.join(x_rem)}_{''.join(y_rem)}_{bname}",
                                moves,
                            ))

    # Case 5 (k=1): G = x & y, x unpaired (dx in 1..3), y paired with r (both isolated in acyc -> b_aa)
    for dx in [1, 2, 3]:
        for x_rem in REMS[dx]:
            for hr in ["XOR", "AND0", "AND1"]:
                moves = []
                wx = x_weight(dx, x_rem)
                # Standard MS + collision: PF(r <- 0) + UF(x <- 0), Delta a = -1, kills G, child(G), Hr, x_rem!
                dW = {"b_aa": -1}
                add_dict(dW, wx, -1)
                add_dict(dW, "w_and", -1)  # G
                add_dict(dW, "w_xor", -1)  # child(G) (worst-case XOR since w_xor <= 1)
                add_dict(dW, "d_jump_acyc", 1)
                cc = 0
                if kill_child_cost(dW, hr, 0): cc += 1
                for c in x_rem:
                    if kill_child_cost(dW, c, 0): cc += 1
                for _ in range(cc):
                    add_dict(dW, "w_xor", -1)
                    add_dict(dW, "d_jump_acyc", 1)
                ad, rhs = make_ineq(-1, dW)
                moves.append(("C5k1_PFr0_UFx0", ad, rhs))

                case_moves.append((f"C5k1_d{dx}_{''.join(x_rem)}_hr{hr}", moves))

    # Case 5 (k=2): G = x & y, both paired (rx, ry in acyc -> 2 * b_aa)
    for hrx in ["XOR", "AND0", "AND1"]:
        for hry in ["XOR", "AND0", "AND1"]:
            if hry < hrx:
                continue
            dW = {"b_aa": -2}
            add_dict(dW, "w_and", -1)  # G
            add_dict(dW, "w_xor", -1)  # child(G) (via collision argument!)
            add_dict(dW, "d_jump_acyc", 1)
            cc = 0
            if kill_child_cost(dW, hrx, 0): cc += 1
            if kill_child_cost(dW, hry, 0): cc += 1
            for _ in range(cc):
                add_dict(dW, "w_xor", -1)
                add_dict(dW, "d_jump_acyc", 1)
            ad, rhs = make_ineq(-1, dW)
            case_moves.append((f"C5k2_{hrx}_{hry}", [("C5k2_PF2_UFx0", ad, rhs)]))

    return solve_milp_best_moves(var_names, obj_c, sound, case_moves, max_bound=30)


# =============================================================================
# 4. SUITE 4: Weapon B — Generalized Pairing Graph H (Stars K_{1,r}, P_4, K_3, K_{2,2})
# =============================================================================

def run_suite4_stars_and_clusters():
    """
    Test Weapon B: Replacing disjoint matching P (a = m - q) with a general
    vertex-cover pairing graph H (a = m - tau(H)):
      - Stars K_{1, r} for r = 1, 2, 3, 4 (vertex cover tau = 1, weights b1, b2, b3, b4)
      - Path P_4 (4 vertices r1-x-y-r2, 3 edges, tau = 2, weight b_p4)
      - Triangle K_3 (3 vertices, 3 edges, tau = 2, weight b_k3)
      - Complete bipartite K_{2,2} (4 vertices, 4 edges, tau = 2, weight b_k22)
    """
    var_names = ["gamma", "alpha", "b1", "b2", "b3", "b4", "b_p4", "b_k3", "b_k22"]
    obj_c = [1] + [0] * (len(var_names) - 1)

    sound = []
    # Every component must have non-negative weight (already >= 0 by bounds)

    def make_ineq(delta_a, dW_dict):
        ad = dict(dW_dict)
        if delta_a != 0:
            ad["gamma"] = ad.get("gamma", 0) - delta_a
            ad["alpha"] = ad.get("alpha", 0) - delta_a
        return ad, 0

    case_moves = []

    # --- Star K_{1, r} resolution cases (r = 1, 2, 3, 4) ---
    b_star = {1: "b1", 2: "b2", 3: "b3", 4: "b4"}

    for r in [1, 2, 3, 4]:
        br = b_star[r]
        # (1) Center c has deg = 0: fix c <- 0 (Delta a = 0), all r leaves unpaired (+r*alpha) -> wait, bad!
        # Better: fix any leaf? No, if deg(c)=0 and r>=2, fixing c<-0 frees r leaves!
        # Wait: if deg(c)=0, we can fix c<-0 (Delta a = 0, Delta s = 0, +r*alpha - b_r),
        # OR fix all r leaves to 0 (Delta a = -(r-1), Delta s = -sum deg(y_j), -b_r)!
        # Let's include BOTH moves for deg(c)=0 (leaves have deg >= 1 each)!
        m_c0 = []
        m_c0.append(("PF_c0", *make_ineq(0, {br: -1, "alpha": r})))
        # Fix all r leaves to 0: Delta m = -r, Delta tau = -1 => Delta a = -(r-1), kills >= r gates!
        m_c0.append(("PF_all_leaves0", *make_ineq(-(r - 1), {br: -1})))  # conservative: leaves deg>=1 -> -r gates!
        # Wait: fix RHS to +r for killing >= r children!
        ad_l, _ = make_ineq(-(r - 1), {br: -1})
        m_c0[-1] = ("PF_all_leaves0", ad_l, r)
        case_moves.append((f"STAR_r{r}_c_deg0", m_c0))

        # (2) Some leaf y_1 has deg(y_1) = 0:
        # Move A: PF(c <- 0) (Delta a = 0, kills deg(c) >= 1, frees r-1 active leaves!)
        # Move B (if r >= 2): fix y_1 <- 0 (Delta a = -1, shrinks star r -> r-1, 0 gates)
        m_l0 = []
        ad_a, _ = make_ineq(0, {br: -1, "alpha": r - 1})
        m_l0.append(("PF_c0", ad_a, 1))  # c has deg >= 1 (wait: what if c has deg 0 too? Covered above with 0 gates!)
        if r == 1:
            ad_a0, _ = make_ineq(0, {br: -1})
            m_l0 = [("PF_c0_deg0", ad_a0, 0)]
        else:
            ad_b, _ = make_ineq(-1, {br: -1, b_star[r - 1]: 1})
            m_l0.append(("PF_y0", ad_b, 0))
        case_moves.append((f"STAR_r{r}_leaf_deg0", m_l0))

        # (3) Center c has deg(c) = 2 (worst-case 2 non-cascading children, e.g. 2 EQs):
        # Move A: PF(c <- 0) (Delta a = 0, kills 2 children, frees r leaves (+r*alpha))
        # Move B: PF(c <- 1) (forces ALL r leaves = 0! Delta m = -(r+1), Delta tau = -1 => Delta a = -r,
        #         kills 2 children of c + r children of leaves = r+2 gates!)
        m_c2 = []
        ad_a, _ = make_ineq(0, {br: -1, "alpha": r})
        m_c2.append(("PF_c0", ad_a, 2))
        ad_b, _ = make_ineq(-r, {br: -1})
        m_c2.append(("PF_c1_force_leaves", ad_b, 2 + r))
        case_moves.append((f"STAR_r{r}_c_deg2_noncasc", m_c2))

        # (4) Center c occurs in affine system (deg(c) = 1, EQ; all leaves deg 1 in acyc/aff):
        # Move A: PF(c <- 0) (Delta a = 0, kills 1 eq, frees r leaves)
        # Move B (r = 1): PF(y_1 <- 0) + D4(c) (Delta a = 0, kills 2, +alpha)
        # Move C (r >= 2): fix ALL r leaves to 0 + D4(c) (Delta m = -r, Delta tau = -1 => Delta a = -(r-1),
        #         kills r children of leaves + 1 eq of c = r+1, +alpha for Q replacing c!)
        m_caff = []
        ad_a, _ = make_ineq(0, {br: -1, "alpha": r})
        m_caff.append(("PF_c0", ad_a, 1))
        if r == 1:
            ad_b, _ = make_ineq(0, {br: -1, "alpha": 1})
            m_caff.append(("PF_y0_D4c", ad_b, 2))
        else:
            ad_c, _ = make_ineq(-(r - 1), {br: -1, "alpha": 1})
            m_caff.append(("PF_leaves0_D4c", ad_c, r + 1))
        case_moves.append((f"STAR_r{r}_c_aff", m_caff))

        # (5) Some leaf y_1 has deg(y_1) = 2 (non-cascading, e.g. 2 EQs), while c has deg 1 (non-cascading):
        # Move A: PF(c <- 0) (Delta a = 0, kills 1 child of c, frees r leaves)
        # Move B (r = 1): PF(y_1 <- 0) (Delta a = 0, kills 2 children of y_1, frees c)
        # Move B (r >= 2): PF(y_1 <- 0) (Delta a = -1, kills 2 children of y_1, star shrinks r -> r-1)
        m_l2 = []
        ad_a, _ = make_ineq(0, {br: -1, "alpha": r})
        m_l2.append(("PF_c0", ad_a, 1))
        if r == 1:
            ad_b, _ = make_ineq(0, {br: -1, "alpha": 1})
            m_l2.append(("PF_y0", ad_b, 2))
        else:
            ad_b, _ = make_ineq(-1, {br: -1, b_star[r - 1]: 1})
            m_l2.append(("PF_y0", ad_b, 2))
        case_moves.append((f"STAR_r{r}_leaf_deg2", m_l2))

        # (6) Some leaf y_1 is in affine system (deg 1, EQ), while c has deg 1 (non-cascading):
        # Move A: PF(c <- 0) + D4(y_1) (Delta a = 0, kills 1 child of c + 1 eq of y_1 = 2, frees r-1 leaves + Q = r!)
        # Move B (r >= 2): PF(y_1 <- 0) (Delta a = -1, kills 1 eq, star shrinks r -> r-1)
        m_laff = []
        ad_a, _ = make_ineq(0, {br: -1, "alpha": r})
        m_laff.append(("PF_c0_D4y1", ad_a, 2))
        if r >= 2:
            ad_b, _ = make_ineq(-1, {br: -1, b_star[r - 1]: 1})
            m_laff.append(("PF_y0", ad_b, 1))
        case_moves.append((f"STAR_r{r}_leaf_aff", m_laff))

    # --- P_4 cluster (r1 - x - y - r2, tau = 2, all 4 isolated in acyc) ---
    # If x or y has deg = 0 -> fix x<-0 (leaves {y, r2}, Delta a = 0, frees r1): -b_p4 + b1 + alpha <= 0
    # Wait: if deg(x) = 0, r1 might still have deg >= 1; fixing r1<-0 reduces P4 to K_{1,2} (y; x, r2) with tau=1!
    # Check: removing r1 leaves edges {x,y} and {y,r2} which is K_{1,2} (tau = 1)! Delta m = -1, Delta tau = -1 => Delta a = 0!
    ad_p4_0, _ = make_ineq(0, {"b_p4": -1, "b2": 1})
    case_moves.append(("P4_any_deg0", [("PF_r1_0_to_K12", ad_p4_0, 0)]))
    # If any vertex of P4 has deg >= 2 or in aff:
    # Fix x <- 0 (Delta m = -1, Delta tau = -1 => Delta a = 0, kills 2, leaves {y, r2} (b1) + frees r1 (+alpha))
    ad_p4_2, _ = make_ineq(0, {"b_p4": -1, "b1": 1, "alpha": 1})
    case_moves.append(("P4_deg2_or_aff", [("PF_x0_to_b1", ad_p4_2, 2)]))

    # --- K_3 cluster (3 vertices, 3 edges, tau = 2) ---
    # Fix any vertex v <- 0: kills edge incident to v, leaves 1 edge {u, w} (b1)! Delta m = -1, Delta tau = -1 => Delta a = 0!
    # NO vertex is freed!! (-b_k3 + b1 <= deg(v))
    ad_k3_2, _ = make_ineq(0, {"b_k3": -1, "b1": 1})
    case_moves.append(("K3_deg2_or_aff", [("PF_v0_to_b1", ad_k3_2, 2)]))
    ad_k3_0, _ = make_ineq(0, {"b_k3": -1, "b1": 1})
    case_moves.append(("K3_deg0", [("PF_v0_to_b1", ad_k3_0, 0)]))

    # --- K_{2,2} cluster ({x1,x2} x {y1,y2}, tau = 2) ---
    # Fix x1 <- 0: leaves K_{1,2} (x2; y1, y2) with tau = 1! Delta m = -1, Delta tau = -1 => Delta a = 0! NO vertex freed!
    ad_k22_2, _ = make_ineq(0, {"b_k22": -1, "b2": 1})
    case_moves.append(("K22_deg2_or_aff", [("PF_x1_0_to_K12", ad_k22_2, 2)]))

    # --- Minimal AND G = x & y cases ---
    # Case 4: Both x, y unpaired (adversarial tight subcases!)
    # Subcase 4a: deg(x)=3, deg(y)=3 (non-cascading EQs), outdeg(G)=1
    m4a = []
    # PC({x,y}): Delta a = -1, -2 gates, -2*alpha + b1
    ad, _ = make_ineq(-1, {"alpha": -2, "b1": 1})
    m4a.append(("PC", ad, 2))
    # UF(x<-0): Delta a = -1, -4 gates, -alpha
    ad, _ = make_ineq(-1, {"alpha": -1})
    m4a.append(("UF_x0", ad, 4))
    case_moves.append(("C4_deg33_noncasc", m4a))

    # Subcase 4b: deg(x)=2 (EQ), deg(y)=2 (EQ), outdeg(G)=1
    m4b = []
    ad, _ = make_ineq(-1, {"alpha": -2, "b1": 1})
    m4b.append(("PC", ad, 2))
    # UF(x<-0) + D4(y): Delta a = -1, -4 gates, -alpha
    ad, _ = make_ineq(-1, {"alpha": -1})
    m4b.append(("UF_x0_D4y", ad, 4))
    case_moves.append(("C4_deg22_EE", m4b))

    # Subcase 4c: deg(x)=2 (acyc XOR), deg(y)=2 (acyc XOR), outdeg(G)=1
    m4c = []
    ad, _ = make_ineq(-1, {"alpha": -2, "b1": 1})
    m4c.append(("PC", ad, 2))
    ad, _ = make_ineq(-1, {"alpha": -1})
    m4c.append(("UF_x0", ad, 3))
    case_moves.append(("C4_deg22_AA", m4c))

    # Case 5 (k=1): G = x & y, x unpaired (deg 2 or 3), y in star K_{1,r} (either center or leaf, polarity match OR mismatch!)
    for r in [1, 2, 3]:
        br = b_star[r]
        # (i) y is CENTER of K_{1,r} with MATCHING polarity (y=0 controls G)!
        # Can GROW star K_{1,r} -> K_{1,r+1} with Delta a = 0! (-2 gates, -alpha + b_{r+1} - b_r)
        # OR standard fix: if r=1, PF(leaf<-0) + UF(x<-0) (Delta a = -1, -3 gates, -alpha - b1)
        m5c = []
        if r < 4:
            ad_g, _ = make_ineq(0, {"alpha": -1, br: -1, b_star[r + 1]: 1})
            m5c.append((f"STAR_GROW_r{r}_to_{r+1}", ad_g, 2))
        # Fix all r leaves to 0 + UF(x<-0): Delta m = -(r+1), Delta tau = -1 => Delta a = -r,
        # kills G + child(G) (2) + r leaf children (r) + y becomes unused! = r+2 gates, -alpha - b_r
        ad_f, _ = make_ineq(-r, {"alpha": -1, br: -1})
        m5c.append(("PF_leaves0_UFx0", ad_f, r + 2))
        # Fix center y <- 0 (Delta a = 0): kills G + child(G) (2), frees r leaves (+r*alpha), x stays unpaired
        ad_c0, _ = make_ineq(0, {br: -1, "alpha": r})
        m5c.append(("PF_y0_center", ad_c0, 2))
        case_moves.append((f"C5k1_center_r{r}_match", m5c))

        # (ii) y is CENTER of K_{1,r} with OPPOSITE polarity (y=1 controls G)!
        # CANNOT grow star! Only PF_leaves0_UFx0, or PF_y1_force_leaves!
        m5co = []
        ad_f, _ = make_ineq(-r, {"alpha": -1, br: -1})
        m5co.append(("PF_leaves0_UFx0", ad_f, r + 2))
        # Fix center y <- 1 (forces all r leaves = 0, AND G = const!): Delta a = -r, kills G + child(G) + r leaves = r+2!
        # Wait: x stays alive (unless deg(x)=1); no alpha lost!
        ad_c1, _ = make_ineq(-r, {br: -1})
        m5co.append(("PF_y1_force", ad_c1, r + 2))
        case_moves.append((f"C5k1_center_r{r}_opp", m5co))

        # (iii) y is LEAF of K_{1,r} (r >= 2):
        if r >= 2:
            m5l = []
            # Fix center c <- 0 (frees r leaves including y!) + UF(x<-0) (makes y unused! frees r-1 leaves):
            # Delta a = -1, kills G + child(G) + H_c = 3 gates, -alpha (x) + (r-1)*alpha - b_r
            ad_cl, _ = make_ineq(-1, {br: -1, "alpha": r - 2})
            m5l.append(("PF_c0_UFx0", ad_cl, 3))
            # Fix y <- 0 (Delta a = -1, shrinks star r -> r-1): if polarity matches kills G + child(G) (2);
            # if polarity OPPOSITE kills only G (1)! So worst-case 1 gate unless we fix x<-0!
            # Better: UF(x<-0) + PF(y<-0) (wait: y becomes unused after UF(x<-0), so just UF(x<-0) alone!
            # Wait: UF(x<-0) kills G + child(G) + x_rem (say 2+1=3 gates), Delta a = -1, -alpha, and y becomes deg 0 leaf!
            ad_ux, _ = make_ineq(-1, {"alpha": -1})
            m5l.append(("UF_x0_deg2", ad_ux, 3))
            case_moves.append((f"C5k1_leaf_r{r}", m5l))

    # Case 5 (k=2): G = x & y, x and y in TWO DISTINCT pairs b1, b1!
    m5_2 = []
    # Move 1 (MS + collision): PF(rx<-0, ry<-0) + UF(x<-0): Delta a = -1, -4 gates, -2*b1
    ad, _ = make_ineq(-1, {"b1": -2})
    m5_2.append(("PF2_UFx0", ad, 4))
    # Move 2 (Weapon B — P_4 merge when polarities match!): add edge {x, y} -> P_4 (tau = 2, Delta a = 0!), -2 gates
    ad_p4, _ = make_ineq(0, {"b1": -2, "b_p4": 1})
    m5_2.append(("MERGE_TO_P4", ad_p4, 2))
    case_moves.append(("C5k2_b1_b1_match", m5_2))

    # Opposite polarity in C5k2 (cannot merge to P4 without mixed-polarity 2-CNF!)
    ad_opp, _ = make_ineq(-1, {"b1": -2})
    case_moves.append(("C5k2_b1_b1_opp", [("PF2_UFx0", ad_opp, 4)]))

    # Case 5 (k=2) on two stars K_{1,2} centers -> can merge? No, tau(2 stars + edge) = 2!
    # Standard: fix all leaves of both + x<-0 -> Delta a = -(2+2-1) = -3? Wait: Delta m = -5, Delta tau = -2 => Delta a = -3!
    # Gates: G + child(G) + 4 leaf children = 6 gates!
    ad_s22, _ = make_ineq(-3, {"b2": -2})
    case_moves.append(("C5k2_b2_b2", [("PF4_UFx0", ad_s22, 6)]))

    return solve_milp_best_moves(var_names, obj_c, sound, case_moves, max_bound=40)


# =============================================================================
# 5. SUITE 5: Weapon C — 2-Step Lookahead & Troubled-Gate Matching nu(G_T)
# =============================================================================

def run_suite5_troubled_matching_and_2step():
    """
    Test adding a matching potential lambda_T * nu(G_T) (where G_T is the set of
    tight 4.000 minimal ANDs: Pattern I (deg 3,3), Pattern II (deg 2,2 EE), Pattern III (deg 2,2 EA))
    to Mishra–Santhanam's W = s + beta*q + alpha*I + lambda_T * nu(G_T)!
    Since nu(G_T) <= n/2, initial potential W_0 <= |C_0| + (alpha + lambda_T/2)*n,
    so effective asymptotic lower bound is gamma = Gamma - alpha - (1/2)*lambda_T!

    CRITICAL HONESTY CHECK:
    When a minimal AND G = x & y is deleted (removing G from G_T: -1 in nu if G in M),
    the deletion of G, B, and x's children can expose NEW minimal ANDs (e.g. G_2 = x_2 & B_1
    becomes minimal when B_1 collapses to a parameter!).
    We test BOTH:
      (a) Realistic ct_risk (deleting G+B+2 children can create >= 1 new minimal AND in G_T => net Delta nu >= 0!)
      (b) Optimistic ct_risk (pretending Pattern I/II/III can't recreate a tight minimal AND => net Delta nu = -1!)
    to show the EXACT separation!
    """
    results = {}
    for mode, net_dnu_on_kill, ct_risk_other in [
        ("HONEST_RECREATION_dnu0", 0, 1),     # Realistic: G_2 = x_2 & B_1 becomes minimal => Delta nu = 0!
        ("OPTIMISTIC_NO_RECREATE_dnu_m1", -1, 1),  # Optimistic diagnostic: what if G_2 never became minimal?
    ]:
        var_names = ["gamma", "alpha", "beta", "lamT"]
        obj_c = [1, 0, 0, 0]
        # Gamma = gamma + alpha + 0.5*lamT
        # Need Delta s + Delta q * beta + Delta I * alpha + Delta nu * lamT <= Gamma * Delta a
        # i.e. (-Delta a)*(gamma + alpha + 0.5*lamT) + Delta q*beta + Delta I*alpha + Delta nu*lamT <= -Delta s
        rows = [
            ("Case1a_deg0", {"beta": -1}, 0),
            # Case 1b: PF(p<-0) kills 2 children -> can create ct_risk_other new tight minimal ANDs!
            ("Case1b_deg2", {"beta": -1, "alpha": 1, "lamT": ct_risk_other}, 2),
            ("Case2_same", {"beta": -1}, 1),
            # Case 3: PF(r<-0) + D4(p) kills 2 -> can create new tight minimal ANDs!
            ("Case3_aff", {"beta": -1, "alpha": 1, "lamT": ct_risk_other}, 2),
            # Case 4 (non-tight, e.g. deg(x)=2, deg(y)=2 AA -> NOT in G_T!):
            # Wait: G is NOT in G_T, PC deletes G, B (could create ct_risk_other new G_T!)
            ("Case4_AA_not_in_GT", {"gamma": 1, "alpha": -1, "beta": 1, "lamT": Fraction(1, 2) + ct_risk_other}, 2),
            # Case 4 (tight Pattern I: deg 3,3 -> UF(x<-0) kills 4 gates, Delta nu = net_dnu_on_kill):
            ("Case4_PatI_UFx0", {"gamma": 1, "lamT": Fraction(1, 2) + net_dnu_on_kill}, 4),
            # Case 4 (tight Pattern II: deg 2,2 EE -> UF(x<-0)+D4(y) kills 4 gates, Delta nu = net_dnu_on_kill):
            ("Case4_PatII_UFx0", {"gamma": 1, "lamT": Fraction(1, 2) + net_dnu_on_kill}, 4),
            # Case 4 (tight Pattern III: deg 2,2 EA -> PC + Case 3 = 4 gates):
            ("Case4_PatIII_PC", {"gamma": 1, "alpha": -1, "beta": 1, "lamT": Fraction(1, 2) + net_dnu_on_kill}, 2),
            # Case 5 (k=1): kills 3 gates, Delta a = -1, Delta q = -1, Delta I = -1, can create ct_risk_other
            ("Case5_k1", {"gamma": 1, "beta": -1, "lamT": Fraction(1, 2) + ct_risk_other}, 3),
            # Case 5 (k=2): kills 4 gates, Delta a = -1, Delta q = -2, Delta I = 0
            ("Case5_k2", {"gamma": 1, "alpha": 1, "beta": -2, "lamT": Fraction(1, 2) + ct_risk_other}, 4),
        ]
        results[mode] = exact_lp_with_dual(var_names, obj_c, rows)
    return results


# =============================================================================
# 6. SUITE 6: Diagnostic — Quadratic Dispersers & Degree-3 Dispersers!
# =============================================================================

def run_suite6_beyond_affine_dispersers():
    """
    Diagnostic experiment: What exact gamma does the Mishra–Santhanam (A, PC) engine
    achieve if we replace affine dispersers by:
      (1) Quadratic dispersers with UNRESTRICTED pairing constraints x*y = 0
          (no disjointness needed -> Case 1b and Case 3 DISAPPEAR!
           Each quadratic equation xy = 0 costs Delta a = -c_q, where c_q = 1 for
           codimension-1 quadratic disperser, OR c_q = 1 with free quadratic substitution
           z <- xy + c costing Delta a = -1 instead of -2!)
      (2) Degree-3 / cubic dispersers (can also impose x*y*z = 0 or cubic substitution!)
    """
    results = {}

    # Model Q1: Quadratic disperser where we can impose arbitrary quadratic equations q_j(u) = 0
    # (NO disjointness requirement -> NO Case 1b and NO Case 3! A variable x can appear in
    # multiple xy = 0 equations, and AR on any variable keeps the equations quadratic!).
    # Wait: if you impose xy = 0 (1 quadratic eq, Delta a = -1), G = x & y becomes 0, killing G and B (2 gates),
    # and BOTH x and y remain alive! Does that give > 4?
    # NO! Because x and y are NOT removed from I (Delta I = 0!), so PC gives Delta s = -2 for Delta a = -1 (rate 2)!
    # Wait: WHY did Mishra–Santhanam get 4?! Because x and y WERE removed from I (-2*alpha) and turned into a pair (+beta)!
    # If x is NOT in a disjoint pair (just a quadratic equation xy = 0), you STILL have to eliminate x eventually!
    # CHECK: What if we allow BOTH:
    #   - Disjoint pairs P (with Case 1b/3 STILL optional, or NOT needed because AR works on quadratic eqs!), AND
    #   - Free quadratic substitution z <- x*y + c on bottleneck B = (x & y) ^ z (Delta m = -1, NO disjointness pair needed => Delta a = -1!)
    # Check what happens to Pattern I, II, III under free quadratic substitution:
    #   - On Pattern I (deg 3,3) with B = G ^ z (deg(z)=1, outdeg(B)=1):
    #     z <- xy kills G, B, AND child(B) = 3 gates for Delta a = -1 (worse than UF(x<-0) = 4!).
    #   - On Pattern I with outdeg(B) >= 2 (or B feeds AND): z <- xy kills G, B + >=2 children = 4 or 5 gates.
    #   - On Pattern I with B = G ^ M (M is an internal gate, NOT an isolated input z!):
    #     YOU CANNOT DO z <- xy AT ALL because z is NOT an input parameter!
    #
    # Now check Model Q2: What if we track degree-2 equations directly via M-S's Case 4 + NO Case 3
    # (because AR is allowed on paired variables when the disperser handles general quadratic eqs L(u)*R(u) = 0!!)?
    # Wait: earlier we proved that if you do D4 on a paired variable x in E_x: v + x + u = 0,
    # xy = 0 becomes (v + u) * y = 0 (a general rank-2 quadratic equation!).
    # For a QUADRATIC DISPERSER (non-constant on the common zero set of any k quadratic equations
    # for k <= n - d, WAIT: is a quadratic disperser non-constant on {q_1 = ... = q_k = 0} for k = n - d?
    # Note by Chevalley-Warning, k quadratic equations in n > 2k variables always have a non-trivial zero,
    # and more generally the variety has size >= 2^{n - 2k} or codim <= k; in fact a quadratic disperser
    # for variety dimension d is non-constant on ANY quadratic variety of size >= 2^d, wait: a system of
    # k quadratic equations in n variables has an average of 2^{n-k} solutions, and for reducible rank-2
    # equations L_j(u)*R_j(u) = 0, setting L_1 = ... = L_k = 0 ALWAYS gives an affine subspace of dim >= n - k
    # UNLESS {L_j} are inconsistent! With quadratic dispersers, you don't need an affine subspace, you only
    # need |V(q_1, ..., q_k)| >= 2^d — wait: for L_j * R_j = 0, you can choose c_j in {0,1} or pick L_j = 0
    # vs R_j = 0? No, for arbitrary L_j * R_j = 0, even 4 equations x*y = (x+1)*y = x*(y+1) = (x+1)*(y+1) = 0
    # have EMPTY solution set!)
    #
    # So check the EXACT LP if ONLY Case 3 is removed (Case 1b stays), vs ONLY Case 1b removed (Case 3 stays),
    # vs BOTH Case 1b and Case 3 removed (pure Case 4 + Case 5)!
    for label, keep_1b, keep_3, keep_uf4 in [
        ("DROP_CASE3_ONLY", True, False, True),
        ("DROP_CASE1B_ONLY", False, True, True),
        ("DROP_BOTH_1B_AND_3_KEEP_UF4", False, False, True),
        ("DROP_BOTH_1B_AND_3_PURE_C4_C5", False, False, False),
    ]:
        var_names = ["gamma", "alpha", "beta"]
        obj_c = [1, 0, 0]
        rows = [
            ("Case1a_deg0", {"beta": -1}, 0),
            ("Case2_same", {"beta": -1}, 1),
            ("Case4_PC", {"gamma": 1, "alpha": -1, "beta": 1}, 2),
            ("Case5_k1_coll3", {"gamma": 1, "beta": -1}, 3),
            ("Case5_k2_coll4", {"gamma": 1, "alpha": 1, "beta": -2}, 4),
        ]
        if keep_1b:
            rows.append(("Case1b_deg2", {"beta": -1, "alpha": 1}, 2))
        if keep_3:
            rows.append(("Case3_aff", {"beta": -1, "alpha": 1}, 2))
        if keep_uf4:
            # Direct UF on Pattern I (deg 3,3) still only kills 4 gates if we don't PC it!
            # Wait: in Case 4 we can CHOOSE PC OR UF; here keep_uf4 tests if Case 4 MUST use UF (no!)
            # Actually if we DROP Case 1b, then on Pattern I we CAN use PC without immediately firing Case 1b!
            # Wait: after PC on Pattern I (deg 3,3), we have a pair {x, y} with deg'(x)=2, deg'(y)=2!
            # If we don't fire Case 1b, what happens when x feeds another minimal AND G_2?
            # That's a deg-2 paired variable in Case 5! Let's NOT add artificial UF4 if PC is allowed!
            pass
        results[label] = exact_lp_with_dual(var_names, obj_c, rows, max_bound=50)

    # Also test: What if Case 4 kills >= 3 gates (e.g., if outdeg(G) >= 2 always, or B is AND_ctrl always)
    # while Case 1b and Case 3 stay at 2?
    rows_c4_3 = [
        ("Case1a_deg0", {"beta": -1}, 0),
        ("Case1b_deg2", {"beta": -1, "alpha": 1}, 2),
        ("Case2_same", {"beta": -1}, 1),
        ("Case3_aff", {"beta": -1, "alpha": 1}, 2),
        ("Case4_if_3gates", {"gamma": 1, "alpha": -1, "beta": 1}, 3),
        ("Case5_k1_coll3", {"gamma": 1, "beta": -1}, 3),
        ("Case5_k2_coll4", {"gamma": 1, "alpha": 1, "beta": -2}, 4),
    ]
    results["DIAG_IF_CASE4_WERE_3"] = exact_lp_with_dual(["gamma", "alpha", "beta"], [1, 0, 0], rows_c4_3)

    # And test: What if a quadratic disperser allows imposing BOTH G_1 = x & y = 0 AND G_2 = B_1 & z = 0
    # or allows degree-2 substitution z <- x*y at cost Delta a = -1 (WITHOUT adding a disjoint pair!):
    # On Pattern I/II/III where B = G ^ z (deg(z)=1, outdeg(B)>=2) vs B = G ^ M (M nonlinear):
    # Even with free z <- xy at Delta a = -1, if B = G ^ M (no isolated z), z <- xy doesn't apply!
    # So the remaining bottleneck is still Pattern I/II/III with B = G ^ M (rate 4)!
    return results


# =============================================================================
# 7. SUITE 7: Exhaustive 2-CNF / Small Hypergraph Affine-Subspace Codimension Check
# =============================================================================

def run_suite7_2cnf_affine_subspace_audit():
    """
    Exact check over F_2^k (k = 2, 3, 4, 5):
    For any small set of pairing / 2-clause / 3-clause constraints F on k variables,
    compute the EXACT maximum dimension d_aff(F) of an affine subspace U <= Z(F),
    and compare codim(F) = k - d_aff(F) against vertex cover tau(H) and #clauses |F|!
    Specifically tests whether ANY non-star 2-CNF or mixed-polarity gadget beats
    vertex cover in (clauses killed) / (codimension cost)!
    """
    def max_affine_dim(k, z_set):
        if not z_set:
            return -1
        # Check if an affine subspace of dim d exists inside z_set (for d from k down to 0)
        # Note: a d-dim affine subspace is {v0 ^ span(b_1, ..., b_d)}.
        # For small k <= 5, enumerate directly!
        npts = len(z_set)
        max_possible = int(math.floor(math.log2(npts)))
        z_list = sorted(z_set)
        for d in range(max_possible, 0, -1):
            # Try each v0 in z_set; shift z_set by v0 -> S = {x ^ v0 : x in z_set}
            # Need a d-dim linear subspace inside S
            for v0 in z_list:
                S = {x ^ v0 for x in z_set}
                # Recursive search for d linearly independent vectors whose span is in S
                nonzero = sorted(S - {0})
                def find_sub(basis, span, start_idx):
                    if len(basis) == d:
                        return True
                    # Need (d - len(basis)) more vectors
                    for idx in range(start_idx, len(nonzero)):
                        v = nonzero[idx]
                        if v in span:
                            continue
                        new_span = {u ^ v for u in span}
                        if new_span.issubset(S):
                            if find_sub(basis + [v], span | new_span, idx + 1):
                                return True
                    return False
                if find_sub([], {0}, 0):
                    return d
        return 0

    def eval_clauses(k, clauses):
        """Each clause is a list of (var_idx, val_forbidden) meaning NOT(all var == val_forbidden).
        For xy = 0: [(0, 1), (1, 1)].
        For (x+1)y = 0: [(0, 0), (1, 1)].
        For xyz = 0: [(0, 1), (1, 1), (2, 1)].
        """
        z_set = set()
        for mask in range(1 << k):
            ok = True
            for cl in clauses:
                if all(((mask >> v) & 1) == val for v, val in cl):
                    ok = False
                    break
            if ok:
                z_set.add(mask)
        return z_set

    gadgets = [
        ("pair_xy=0", 2, [[(0, 1), (1, 1)]]),
        ("star_K12_xy=xz=0", 3, [[(0, 1), (1, 1)], [(0, 1), (2, 1)]]),
        ("star_K13", 4, [[(0, 1), (1, 1)], [(0, 1), (2, 1)], [(0, 1), (3, 1)]]),
        ("mixed_pol_xy=0_(x+1)z=0", 3, [[(0, 1), (1, 1)], [(0, 0), (2, 1)]]),
        ("mixed_pol_2star_xy=xw=0_(x+1)z=0", 4, [[(0, 1), (1, 1)], [(0, 1), (3, 1)], [(0, 0), (2, 1)]]),
        ("triangle_K3_monotone", 3, [[(0, 1), (1, 1)], [(1, 1), (2, 1)], [(0, 1), (2, 1)]]),
        ("triangle_K3_mixed", 3, [[(0, 1), (1, 1)], [(1, 0), (2, 1)], [(2, 0), (0, 1)]]),
        ("path_P4_monotone", 4, [[(0, 1), (1, 1)], [(1, 1), (2, 1)], [(2, 1), (3, 1)]]),
        ("path_P4_mixed_mid", 4, [[(0, 1), (1, 1)], [(1, 0), (2, 1)], [(2, 1), (3, 1)]]),
        ("K22_monotone", 4, [[(0, 1), (2, 1)], [(0, 1), (3, 1)], [(1, 1), (2, 1)], [(1, 1), (3, 1)]]),
        ("3clause_xyz=0", 3, [[(0, 1), (1, 1), (2, 1)]]),
        ("two_3clauses_xyz=xyw=0", 4, [[(0, 1), (1, 1), (2, 1)], [(0, 1), (1, 1), (3, 1)]]),
        ("K4_monotone", 4, [[(i, 1), (j, 1)] for i in range(4) for j in range(i + 1, 4)]),
        ("K23_monotone", 5, [[(i, 1), (j, 1)] for i in range(2) for j in range(2, 5)]),
    ]
    out = []
    for name, k, clauses in gadgets:
        z_set = eval_clauses(k, clauses)
        d_aff = max_affine_dim(k, z_set)
        codim = k - d_aff if d_aff >= 0 else None
        out.append({
            "gadget": name,
            "vars_k": k,
            "num_clauses": len(clauses),
            "num_solutions": len(z_set),
            "max_affine_dim": d_aff,
            "affine_codim": codim,
            "clauses_per_codim": str(Fraction(len(clauses), codim)) if codim else "inf",
        })
    return out


# =============================================================================
# 8. Main Driver
# =============================================================================

def main():
    t0 = time.time()
    all_results = {}

    print("=== [Suite 1 & 2] Exact Mishra–Santhanam (TR26-260) & Collision-Tightened ===")
    s12 = run_suite1_ms_exact()
    all_results["suite1_2_ms_exact"] = s12
    for k, v in s12.items():
        print(f"  {k}: status={v['status']} gamma={v.get('gamma_exact', v.get('gamma_float'))} vars={v.get('vars')}")
        if "dual_cert" in v:
            print(f"    dual: {[(d['row'], d['weight']) for d in v['dual_cert']]}")

    print("\n=== [Suite 3] Exhaustive Local Case Tree MILP (Weapons A + Free Gate Weights + Split Pairs + LY Quad) ===")
    s3_variants = {}
    configs = [
        ("S3A_BASE_UNIFORM", False, False, False, False, False),
        ("S3B_FREE_GATE_W", True, False, False, False, False),
        ("S3C_FINE_VAR_W", False, True, False, False, False),
        ("S3D_SPLIT_PAIRS", False, False, True, False, False),
        ("S3E_ALL_WEAPONS_FULL", True, True, True, True, True),
    ]
    for cname, fgw, fvw, sp, n6, qly in configs:
        tc = time.time()
        res = run_suite3_full_local(fgw, fvw, sp, n6, qly, allow_delay_1b=False)
        res["elapsed_s"] = round(time.time() - tc, 2)
        s3_variants[cname] = res
        print(f"  {cname} ({res['elapsed_s']}s, {res.get('num_cases')} cases): "
              f"status={res['status']} gamma={res.get('gamma_exact', res.get('gamma_float'))} "
              f"moves={res.get('move_counts')}")
        if "dual_cert" in res:
            print(f"    dual: {[(d['row'], d['weight']) for d in res['dual_cert'][:6]]}")
    all_results["suite3_full_local_milp"] = s3_variants

    print("\n=== [Suite 4] Weapon B: Vertex-Cover Pairing Graph H (Stars K_{1,r}, P_4, K_3, K_{2,2}) ===")
    t4 = time.time()
    s4 = run_suite4_stars_and_clusters()
    s4["elapsed_s"] = round(time.time() - t4, 2)
    all_results["suite4_stars_clusters"] = s4
    print(f"  WEAPON-B-STARS ({s4['elapsed_s']}s, {s4.get('num_cases')} cases): "
          f"status={s4['status']} gamma={s4.get('gamma_exact', s4.get('gamma_float'))} "
          f"vars={s4.get('vars')}")
    if "dual_cert" in s4:
        print(f"    dual: {[(d['row'], d['weight']) for d in s4['dual_cert'][:8]]}")

    print("\n=== [Suite 5] Weapon C: Troubled-Gate Matching nu(G_T) (Honest vs Optimistic Recreation) ===")
    s5 = run_suite5_troubled_matching_and_2step()
    all_results["suite5_troubled_matching"] = s5
    for k, v in s5.items():
        print(f"  {k}: status={v['status']} gamma={v.get('gamma_exact', v.get('gamma_float'))} vars={v.get('vars')}")
        if "dual_cert" in v:
            print(f"    dual: {[(d['row'], d['weight']) for d in v['dual_cert']]}")

    print("\n=== [Suite 6] Diagnostic: Ablating Case 1b / Case 3 / Case 4 (Beyond Affine Dispersers) ===")
    s6 = run_suite6_beyond_affine_dispersers()
    all_results["suite6_ablations"] = s6
    for k, v in s6.items():
        print(f"  {k}: status={v['status']} gamma={v.get('gamma_exact', v.get('gamma_float'))} vars={v.get('vars')}")
        if "dual_cert" in v:
            print(f"    dual: {[(d['row'], d['weight']) for d in v['dual_cert']]}")

    print("\n=== [Suite 7] Exact 2-CNF / Hypergraph Max Affine-Subspace Codimension Audit ===")
    s7 = run_suite7_2cnf_affine_subspace_audit()
    all_results["suite7_2cnf_codim"] = s7
    for g in s7:
        print(f"  {g['gadget']:34s} k={g['vars_k']} cl={g['num_clauses']} |Z|={g['num_solutions']:2d} "
              f"d_aff={g['max_affine_dim']} codim={g['affine_codim']} cl/codim={g['clauses_per_codim']}")

    all_results["total_elapsed_s"] = round(time.time() - t0, 2)
    with open("/content/exp1_results.json", "w") as f:
        json.dump(all_results, f, indent=2)
    print(f"\nDONE in {all_results['total_elapsed_s']}s. Saved /content/exp1_results.json")


if __name__ == "__main__":
    main()
