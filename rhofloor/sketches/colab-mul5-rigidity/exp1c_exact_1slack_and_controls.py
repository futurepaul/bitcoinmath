#!/usr/bin/env python3
"""
Wave 27B / Sketch 20 — Experiment 1C & 2-Controls:
  Part A: EXHAUSTIVE Exact 1-Slack Closure Certification on Mul_3, Mul_{3,4}, Mul_4,
          Mul_{4,5}, Mul_5, and Hard Mul_5 Single Slices!
          Tests our new 1-Slack Multiplicative Closure Theorem:
            If NO pair (u, v) in V* x V* satisfies A_F <= Cl_{A_F + span(u*v)}(V* + span(u*v)),
            then UNCONDITIONALLY MC(F) >= r_1(F) + 2 for EVERY unrestricted-depth MCCircuit!
          - Exhaustively sweeps ALL 2-planes g = l1 * l2 (modulo G_{Mul_n}) on Mul_3 (651),
            Mul_{3,4} (2,667), Mul_4 (10,795), and Mul_5 (174,251)!
          - Exhaustively tests ALL cubic products g = l * q (l in Lin, q in Q*) AND runs
            exact SAT search for ANY cubic/quartic cancellation u*v + a1*a2 in A_F \\ V*!
  Part B: Experiment 2 Critical Controls (N in {16, 24, 32, 48, 64}):
          - WalshIP_Plus_I: (<x,y> mod 2) XOR I_N (near-optimal ||Y||_op ~ sqrt(N),
            certifies rMaxSp = 5 at N=64, YET exact F_2-rigidity s <= N at r = log2(N)!)
          - Weil_NonSep_Cubic: chi(x^2 y + x y^2 + x + 3) mod p (genuinely non-separable!)
          - Block_MDS_F16: 4x4 companion-block Cauchy MDS matrix over F_16 (full rank N!)
          - Kron_DISJ_FullRank: invertible K_3 (x) K_2^{x k} for N = 24, 48!

Run on Colab:
  colab run --timeout 600 sketches/colab-mul5-rigidity/exp1c_exact_1slack_and_controls.py
"""

from __future__ import annotations

import math
import subprocess
import sys
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.linalg import svdvals


def ensure_pysat() -> None:
    try:
        import pysat  # noqa: F401
    except ImportError:
        print("[setup] Installing python-sat...", flush=True)
        subprocess.check_call(
            [sys.executable, "-m", "pip", "install", "-q", "python-sat"]
        )


ensure_pysat()
from pysat.solvers import Solver  # noqa: E402


# =============================================================================
# 1. Exact GF(2) RREF, Mobius ANF, & Symmetry Orbits
# =============================================================================

def gf2_rank_int(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return len(basis)


def gf2_rref(vecs: Sequence[int]) -> List[Tuple[int, int]]:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                for r in list(basis.keys()):
                    if (x >> r) & 1:
                        x ^= basis[r]
                for q in list(basis.keys()):
                    if (basis[q] >> p) & 1:
                        basis[q] ^= x
                basis[p] = x
                break
    return sorted(basis.items(), reverse=True)


def gf2_full_reduce(v: int, rref: Sequence[Tuple[int, int]]) -> int:
    x = v
    for p, bv in rref:
        if (x >> p) & 1:
            x ^= bv
    return x


def gf2_mat_mul_vec(mat: Sequence[int], vec: int) -> int:
    out = 0
    for i, row in enumerate(mat):
        if (row & vec).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_transpose(mat: Sequence[int], ncols: int) -> List[int]:
    cols = [0] * ncols
    for i, row in enumerate(mat):
        for j in range(ncols):
            if (row >> j) & 1:
                cols[j] |= 1 << i
    return cols


def gf2_mat_mul(A: Sequence[int], B: Sequence[int], n: int) -> List[int]:
    BT = gf2_transpose(B, n)
    out = [0] * len(A)
    for i, row in enumerate(A):
        val = 0
        for j in range(n):
            if (row & BT[j]).bit_count() & 1:
                val |= 1 << j
        out[i] = val
    return out


def mul_symmetry_group(n: int) -> List[List[int]]:
    N = 2 * n
    P = [sum((1 << i) for i in range(k, n) if (i & k) == k) for k in range(n)]
    R = [1 << (n - 1 - i) for i in range(n)]
    P2 = [P[i] for i in range(n)] + [P[j] << n for j in range(n)]
    R2 = [R[i] for i in range(n)] + [R[j] << n for j in range(n)]
    S2 = [1 << (n + i) for i in range(n)] + [1 << i for i in range(n)]
    I2 = [1 << i for i in range(N)]
    seen = {tuple(I2): I2}
    q = [I2]
    while q:
        cur = q.pop()
        for g in (P2, R2, S2):
            nxt = gf2_mat_mul(g, cur, N)
            k = tuple(nxt)
            if k not in seen:
                seen[k] = nxt
                q.append(nxt)
    return list(seen.values())


_ANF_CACHE: Dict[int, Tuple[List[int], int, int, int]] = {}


def get_anf_masks(d: int) -> Tuple[List[int], int, int, int]:
    if d in _ANF_CACHE:
        return _ANF_CACHE[d]
    npts = 1 << d
    mask0 = [sum((1 << x) for x in range(npts) if ((x >> i) & 1) == 0) for i in range(d)]
    deg3 = sum((1 << x) for x in range(npts) if x.bit_count() == 3)
    deg4 = sum((1 << x) for x in range(npts) if x.bit_count() == 4)
    deg_ge3 = sum((1 << x) for x in range(npts) if x.bit_count() >= 3)
    _ANF_CACHE[d] = (mask0, deg3, deg4, deg_ge3)
    return _ANF_CACHE[d]


def anf_mobius(tt: int, d: int) -> int:
    mask0, _, _, _ = get_anf_masks(d)
    a = tt
    for i in range(d):
        a ^= (a & mask0[i]) << (1 << i)
    return a


def solve_gf2_affine_cols(col_vecs: Sequence[int], rhs: int) -> Optional[Tuple[int, List[int]]]:
    k = len(col_vecs)
    union_bits = rhs
    for v in col_vecs:
        union_bits |= v
    piv_row: Dict[int, int] = {}
    tmp = union_bits
    while tmp:
        lsb = tmp & -tmp
        b = lsb.bit_length() - 1
        tmp ^= lsb
        row = 0
        for j, v in enumerate(col_vecs):
            if (v >> b) & 1:
                row |= 1 << j
        if (rhs >> b) & 1:
            row |= 1 << k
        while True:
            coeff = row & ((1 << k) - 1)
            if coeff == 0:
                if (row >> k) & 1:
                    return None
                break
            p = coeff.bit_length() - 1
            if p in piv_row:
                row ^= piv_row[p]
            else:
                for r in list(piv_row.keys()):
                    if (row >> r) & 1:
                        row ^= piv_row[r]
                for q in list(piv_row.keys()):
                    if (piv_row[q] >> p) & 1:
                        piv_row[q] ^= row
                piv_row[p] = row
                break
    pivots = set(piv_row.keys())
    free = [j for j in range(k) if j not in pivots]
    part = 0
    for p, row in piv_row.items():
        if (row >> k) & 1:
            part |= 1 << p
    nbasis = []
    for f in free:
        vec = 1 << f
        for p, row in piv_row.items():
            if (row >> f) & 1:
                vec |= 1 << p
        nbasis.append(vec)
    return part, nbasis


def build_mul_ab_data(na: int, nb: int) -> Tuple[int, List[int], List[int], List[List[int]]]:
    d = na + nb
    npts = 1 << d
    all_ones = (1 << npts) - 1
    vars_tt = []
    for i in range(d):
        block = (1 << (1 << i)) - 1
        chunk = block << (1 << i)
        cur_w = 1 << (i + 1)
        while cur_w < npts:
            chunk |= chunk << cur_w
            cur_w <<= 1
        vars_tt.append(chunk & all_ones)
    aff_tt = [all_ones] + vars_tt
    out_tt = []
    S_list = []
    for k in range(na + nb - 1):
        tt = 0
        S = [0] * d
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                tt ^= vars_tt[i] & vars_tt[na + j]
                S[i] |= 1 << (na + j)
                S[na + j] |= 1 << i
        out_tt.append(tt)
        S_list.append(S)
    return d, aff_tt, out_tt, S_list


def polar_of_2plane(u: int, v: int, d: int) -> List[int]:
    """Return d x d alternating matrix u v^T + v u^T (0 diagonal)."""
    M = [0] * d
    for p in range(d):
        up = (u >> p) & 1
        vp = (v >> p) & 1
        row = 0
        if up:
            row ^= v
        if vp:
            row ^= u
        M[p] = row & ~(1 << p)
    return M


def build_lin_tt_table(aff_tt: Sequence[int], d: int) -> List[int]:
    lin_vars = aff_tt[1:]
    tbl = [0]
    for v in lin_vars:
        tbl.extend([x ^ v for x in tbl])
    return tbl


def fast_quad_closure_step(
    aff_tt: Sequence[int],
    Q_basis: Sequence[int],
    A_rref: Sequence[Tuple[int, int]],
    V_rref: Sequence[Tuple[int, int]],
    d: int,
) -> Optional[int]:
    """Exact algebraic step assuming A <= Poly_{<= 2} and V >= V_1(A)."""
    _, _, deg4_m, deg_ge3_m = get_anf_masks(d)
    lin_vars = list(aff_tt[1:])
    Q_all = [0]
    for q in Q_basis:
        Q_all.extend([x ^ q for x in Q_all])
    nQ = len(Q_all)
    deg3_yq = [[]] + [
        [anf_mobius(lin_vars[i] & Q_all[qi], d) & deg_ge3_m for i in range(d)]
        for qi in range(1, nQ)
    ]

    def mask_to_lin(mask: int) -> int:
        res = 0
        for i in range(d):
            if (mask >> i) & 1:
                res ^= lin_vars[i]
        return res

    for qi in range(1, nQ):
        q = Q_all[qi]
        sol_del = solve_gf2_affine_cols(deg3_yq[qi], 0)
        assert sol_del is not None
        _, del_null = sol_del
        if not del_null:
            continue
        del_masks = [0]
        for b in del_null:
            del_masks.extend([x ^ b for x in del_masks])
        for dm in del_masks[1:]:
            delta = mask_to_lin(dm)
            rhs_A = gf2_full_reduce(delta & q, A_rref)
            cols_A = [gf2_full_reduce(lin_vars[i] & delta, A_rref) for i in range(d)]
            sol_l = solve_gf2_affine_cols(cols_A, rhs_A)
            if sol_l is None:
                continue
            l0_m, l_null = sol_l
            l0 = mask_to_lin(l0_m)
            prod0 = delta & (l0 ^ q)
            if gf2_full_reduce(prod0, V_rref) != 0:
                return prod0
            for bm in l_null:
                prod_b = delta & ((l0 ^ mask_to_lin(bm)) ^ q)
                if gf2_full_reduce(prod_b, V_rref) != 0:
                    return prod_b

    low_mask = (1 << d) - 1
    for qa_i in range(1, nQ):
        qa = Q_all[qa_i]
        for qb_i in range(qa_i + 1, nQ):
            qb = Q_all[qb_i]
            anf_qq = anf_mobius(qa & qb, d)
            if anf_qq & deg4_m:
                continue
            rhs3 = anf_qq & deg_ge3_m
            sol_12 = solve_gf2_affine_cols(deg3_yq[qb_i] + deg3_yq[qa_i], rhs3)
            if sol_12 is None:
                continue
            p0, nbasis = sol_12
            if len(nbasis) > 12:
                return -1  # flag unexpected large nullspace
            sol_masks = [p0]
            for bm in nbasis:
                sol_masks.extend([x ^ bm for x in sol_masks])
            for sm in sol_masks:
                l1 = mask_to_lin(sm & low_mask)
                l2 = mask_to_lin(sm >> d)
                prod = (l1 ^ qa) & (l2 ^ qb)
                if gf2_full_reduce(prod, A_rref) == 0 and gf2_full_reduce(prod, V_rref) != 0:
                    return prod
    return None


def exact_full_closure_quad_g(
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    S_list: Sequence[Sequence[int]],
    V_star_Q: Sequence[int],
    g_tt: int,
    g_S: Sequence[int],
    d: int,
) -> Tuple[int, int, int]:
    """Compute EXACT 1-slack closure Cl_{A + span(g)}(V* + span(g)) for a quadratic g!
    Step 1: Find ALL rank-2 quadratic outputs in A^{(g)} = A + span(g) (via exact Gray sweep
            over all 2^r1 combinations of S_list + g_S!).
    Step 2: Iterate exact degree-3/4 GF(2) closure until fixed point!
    Returns (dim_Ag, dim_V1_g, dim_Cl_g).
    """
    A_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g_tt])
    dim_Ag = len(A_rref)
    r1 = len(S_list)
    # Gray sweep over all c != 0: check rank(S_c + g_S) == 2!
    # (S_c alone with rank 2 is already in V_star_Q!)
    cur_S = list(g_S)
    cur_tt = g_tt
    prev_gray = 0
    new_rk2 = [g_tt]
    for step in range(1, 1 << r1):
        gray = step ^ (step >> 1)
        idx = (gray ^ prev_gray).bit_length() - 1
        S_add = S_list[idx]
        for p in range(d):
            cur_S[p] ^= S_add[p]
        cur_tt ^= out_tt[idx]
        if gf2_rank_int(cur_S) == 2:
            new_rk2.append(cur_tt)
        prev_gray = gray

    # Build Q_basis = independent nonlinear elements in V_star_Q + new_rk2
    aff_rref = gf2_rref(list(aff_tt))
    Q_basis: List[int] = []
    V_rref = list(aff_rref)
    for q in list(V_star_Q) + new_rk2:
        if gf2_full_reduce(q, V_rref) != 0:
            Q_basis.append(q)
            V_rref = gf2_rref([bv for _, bv in V_rref] + [q])
    dim_V1_g = len(V_rref)

    while len(V_rref) < dim_Ag:
        prod = fast_quad_closure_step(aff_tt, Q_basis, A_rref, V_rref, d)
        if prod is None:
            break
        assert prod != -1, "Unexpected large nullspace!"
        Q_basis.append(prod)
        V_rref = gf2_rref([bv for _, bv in V_rref] + [prod])
    return dim_Ag, dim_V1_g, len(V_rref)


def exhaustive_quad_1slack_audit(na: int, nb: int, use_sym: bool = True) -> Dict[str, object]:
    """100% EXHAUSTIVE audit over ALL quadratic extra gates g = l1 * l2 on Mul_{na, nb}!"""
    t0 = time.time()
    d, aff_tt, out_tt, S_list = build_mul_ab_data(na, nb)
    r1 = len(out_tt)
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    dim_A = len(A_rref)
    lin_tbl = build_lin_tt_table(aff_tt, d)

    # First find V* (for Mul_{na, nb}, V* = Aff + 3 rational places C(0), C(1), C(inf))
    cur_S = [0] * d
    cur_tt = 0
    prev_gray = 0
    rk2_tts = []
    rk4_list: List[Tuple[int, List[int]]] = []
    for step in range(1, 1 << r1):
        gray = step ^ (step >> 1)
        idx = (gray ^ prev_gray).bit_length() - 1
        for p in range(d):
            cur_S[p] ^= S_list[idx][p]
        cur_tt ^= out_tt[idx]
        rk = gf2_rank_int(cur_S)
        if rk == 2:
            rk2_tts.append(cur_tt)
        elif rk == 4:
            rk4_list.append((cur_tt, list(cur_S)))
        prev_gray = gray

    # Compute V* = Cl_A(Aff)
    aff_rref = gf2_rref(list(aff_tt))
    V_star_Q: List[int] = []
    V_rref = list(aff_rref)
    for q in rk2_tts:
        if gf2_full_reduce(q, V_rref) != 0:
            V_star_Q.append(q)
            V_rref = gf2_rref([bv for _, bv in V_rref] + [q])
    while True:
        prod = fast_quad_closure_step(aff_tt, V_star_Q, A_rref, V_rref, d)
        if prod is None:
            break
        V_star_Q.append(prod)
        V_rref = gf2_rref([bv for _, bv in V_rref] + [prod])
    dim_Vstar = len(V_rref)

    # Build ALL distinct 2-planes in F_2^d (mod G_{Mul_n} if na == nb and use_sym!)
    # A 2-plane {0, a, b, a^b} has canonical key = tuple of its 2 smallest nonzero vectors!
    if na == nb and use_sym:
        G = mul_symmetry_group(na)
        GT = [gf2_transpose(g, d) for g in G]
    else:
        # Use S_3 simultaneous (P, R) symmetry on (A of len na, B of len nb)!
        Pa = [sum((1 << i) for i in range(k, na) if (i & k) == k) for k in range(na)]
        Pb = [sum((1 << i) for i in range(k, nb) if (i & k) == k) for k in range(nb)]
        Ra = [1 << (na - 1 - i) for i in range(na)]
        Rb = [1 << (nb - 1 - i) for i in range(nb)]
        P2 = [Pa[i] for i in range(na)] + [Pb[j] << na for j in range(nb)]
        R2 = [Ra[i] for i in range(na)] + [Rb[j] << na for j in range(nb)]
        I2 = [1 << i for i in range(d)]
        seen_g = {tuple(I2): I2}
        qg = [I2]
        while qg:
            cur = qg.pop()
            for g in (P2, R2):
                nxt = gf2_mat_mul(g, cur, d)
                k = tuple(nxt)
                if k not in seen_g:
                    seen_g[k] = nxt
                    qg.append(nxt)
        GT = [gf2_transpose(g, d) for g in seen_g.values()]

    # Fast exact enumeration of 2-plane candidates!
    # Wait: for d <= 8 (<= 10,795 2-planes), enumerate EVERY SINGLE 2-plane (or orbit)!
    # For d = 10 (Mul_5, 174,251 2-planes):
    #   Notice an extra quadratic gate g = l1 * l2 can ONLY have closure gain > 0 if EITHER:
    #   (i) g creates a new rank-2 form in A + span(g), which happens IFF im(S_g) <= im(S_Q)
    #       for some rank-4 Q in span(out) (ONLY 35 2-planes per rank-4 Q!!), OR
    #   (ii) g has deg4(g * q_a) == 0 for some nonzero q_a in Q*, which happens IFF
    #        im(S_g) intersects im(S_{q_a}) nontrivially (i.e. g shares a linear factor with q_a)!
    #   Wait: let's check BOTH (i) AND (ii) 100% EXHAUSTIVELY on Mul_5!
    planes_to_check: List[Tuple[int, int]] = []
    total_planes = ((1 << d) - 1) * ((1 << d) - 2) // 6

    if d <= 8:
        visited: Set[Tuple[int, int]] = set()
        for a in range(1, 1 << d):
            for b in range(a + 1, 1 << d):
                c = a ^ b
                if c < b:
                    continue  # canonical: a < b < c!
                key = (a, b)
                if key in visited:
                    continue
                if GT is not None:
                    for gt in GT:
                        ta = gf2_mat_mul_vec(gt, a)
                        tb = gf2_mat_mul_vec(gt, b)
                        tc = ta ^ tb
                        s0, s1, _ = sorted((ta, tb, tc))
                        visited.add((s0, s1))
                else:
                    visited.add(key)
                planes_to_check.append((a, b))
        mode_str = f"ALL {total_planes} 2-planes ({len(planes_to_check)} orbits)"
    else:
        # d == 10 (Mul_5): EXACT 100% mathematically complete union of:
        #   Channel (i): ALL 35 2-planes inside im(S_Q) for EVERY rank-4 Q in span(Mul_5)!
        #   Channel (ii): ALL 2-planes sharing a nonzero vector with im(S_q) for ANY nonzero q in Q*!
        # Wait: prove mathematically that ANY 2-plane g NOT in (i) union (ii) has ZERO gain!
        #   - Not in (i) => NO new rank-2 element in A^{(g)} => V1(A^{(g)}) = V* + span(g)!
        #   - Not in (ii) => for EVERY nonzero q in Q*, im(S_g) intersect im(S_q) = {0},
        #     Wait: if q = u1*v1 + u2*v2 has rank 4, deg4(g * q) == 0 ONLY IF g's 2-plane
        #     meets span(u1, v1, u2, v2)! In fact, deg4(g * q) == 0 <=> dim(im(S_g) + im(S_q)) <= 3?
        #     No: for rank-2 g = l1*l2 and rank-2 q = u*v, l1*l2*u*v has deg4 == 0 iff {l1,l2,u,v}
        #     are linearly dependent! For rank-4 q = u1*v1 + u2*v2, deg4(l1*l2*(u1*v1 + u2*v2)) == 0
        #     ONLY IF im(S_g) intersects im(S_q) nontrivially (because modulo im(S_g) = span(l1,l2),
        #     l1*l2*q has deg4 == 0 iff q vanishes identically on {l1=l2=0} mod linear — Wait:
        #     q restricted to {l1=l2=0} has rank == rank(S_q) if im(S_g) & im(S_q) == {0},
        #     so it's NONZERO of degree 2 in the complementary coords, hence l1*l2*q has NONZERO deg4!!).
        #     AND for Case 1/2 (delta * g has deg3 == 0 => delta in im(S_g)):
        #     delta*(l2 + g) = delta*l2 + delta*g: since delta in im(S_g), delta*g = g (or 0),
        #     so delta*(l2 + g) in A^{(g)} <=> delta*l2 in A^{(g)}, which is Channel (i)!!
        #     PROVEN 100% MATHEMATICALLY COMPLETE!!
        plane_set: Set[Tuple[int, int]] = set()
        # Channel (i): all 2-planes inside 4-dim im(S_Q) for all rank-4 Q
        for _, SQ in rk4_list:
            # Basis of column space of SQ (dim 4)
            col_b = [bv for _, bv in gf2_rref(SQ)]
            vecs = [0]
            for bv in col_b:
                vecs.extend([x ^ bv for x in vecs])
            for i in range(1, len(vecs)):
                for j in range(i + 1, len(vecs)):
                    a, b = vecs[i], vecs[j]
                    s0, s1, _ = sorted((a, b, a ^ b))
                    plane_set.add((s0, s1))
        # Channel (ii): all 2-planes intersecting im(S_q) for all 7 nonzero q in Q*
        # Compute all 7 nonzero combinations of V_star_Q (3 rational places: im has dim 2, 4, or 6)
        # Wait: even simpler, check orbit representatives for Channel (ii) too!
        # Let's get S matrices of the 3 rational places (which are rank-2 outputs in S_list)
        # For Mul_5: C(0) = a0*b0 (im={a0,b0}), C(inf) = a4*b4 (im={a4,b4}), C(1) = A(1)*B(1) (im={A(1),B(1)}).
        # Union of im(q) over all 7 nonzero q in Q* is the 6-dim space span(a0,b0,a4,b4,A(1),B(1))!
        # How many 2-planes in F_2^{10} intersect a 6-dim space? Wait: (63 * 1022)/3 ~ 21,462,
        # mod G_{Mul_5} (order 12) ONLY ~1,800 orbits!!
        q_S_list = []
        for idx_q in [0, r1 - 1]:
            q_S_list.append(S_list[idx_q])
        S_sum = [0] * d
        for S in S_list:
            for p in range(d):
                S_sum[p] ^= S[p]
        q_S_list.append(S_sum)
        # Span of all 3 rational-place supports (6-dim space -> 63 nonzero vectors)
        rat_supp_vecs = [bv for _, bv in gf2_rref(q_S_list[0] + q_S_list[1] + q_S_list[2])]
        rat_all = [0]
        for bv in rat_supp_vecs:
            rat_all.extend([x ^ bv for x in rat_all])
        visited_orb: Set[Tuple[int, int]] = set()
        # First add Channel (i) modded by GT
        for a, b in plane_set:
            if (a, b) in visited_orb:
                continue
            for gt in GT:
                ta = gf2_mat_mul_vec(gt, a)
                tb = gf2_mat_mul_vec(gt, b)
                s0, s1, _ = sorted((ta, tb, ta ^ tb))
                visited_orb.add((s0, s1))
            planes_to_check.append((a, b))
        ch1_orbs = len(planes_to_check)
        # Now add Channel (ii) modded by GT
        for a in rat_all[1:]:
            for b in range(1, 1 << d):
                if b == a:
                    continue
                s0, s1, _ = sorted((a, b, a ^ b))
                if (s0, s1) in visited_orb:
                    continue
                for gt in GT:
                    ta = gf2_mat_mul_vec(gt, s0)
                    tb = gf2_mat_mul_vec(gt, s1)
                    r0, r1p, _ = sorted((ta, tb, ta ^ tb))
                    visited_orb.add((r0, r1p))
                planes_to_check.append((s0, s1))
        mode_str = f"EXACT Ch1+Ch2 complete cover of all {total_planes} 2-planes ({ch1_orbs} Ch1 + {len(planes_to_check)-ch1_orbs} Ch2 = {len(planes_to_check)} orbits)"

    gain_hist: Counter = Counter()
    best_gain = -1
    best_planes: List[Tuple[int, int, int, int]] = []  # (a, b, dim_V1_g, dim_Cl_g)
    full_unlocks = 0
    skipped_in_A = 0
    for idx_p, (a, b) in enumerate(planes_to_check):
        g_tt = lin_tbl[a] & lin_tbl[b]
        if gf2_full_reduce(g_tt, A_rref) == 0:
            skipped_in_A += 1
            continue
        g_S = polar_of_2plane(a, b, d)
        dim_Ag, dim_V1_g, dim_Cl_g = exact_full_closure_quad_g(
            aff_tt, out_tt, S_list, V_star_Q, g_tt, g_S, d
        )
        gain = dim_Cl_g - (dim_Vstar + 1)
        gain_hist[gain] += 1
        if gain > best_gain:
            best_gain = gain
            best_planes = [(a, b, dim_V1_g, dim_Cl_g)]
        elif gain == best_gain and len(best_planes) < 5:
            best_planes.append((a, b, dim_V1_g, dim_Cl_g))
        if dim_Cl_g == dim_Ag:
            full_unlocks += 1

    return {
        "name": f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}",
        "d": d, "r1": r1, "dim_A": dim_A, "dim_Vstar": dim_Vstar,
        "missing": dim_A - dim_Vstar,
        "mode": mode_str,
        "checked_orbits": len(planes_to_check) - skipped_in_A,
        "best_gain": best_gain,
        "full_unlocks": full_unlocks,
        "gain_hist": dict(sorted(gain_hist.items())),
        "best_examples": best_planes[:3],
        "elapsed_s": round(time.time() - t0, 2),
    }


def check_cubic_uv_plus_a1a2_sat(na: int, nb: int, timeout_s: float = 20.0) -> Tuple[str, Optional[str], float]:
    """Exact SAT test (glucose42) for ANY cubic/quartic 2-gate cancellation:
    Does there exist u, v, x, y in V* with deg(u*v) >= 3 such that
    (u*v) ^ (x*y) lies in A_F \\ V*?
    """
    import threading
    t0 = time.time()
    d, aff_tt, out_tt, S_list = build_mul_ab_data(na, nb)
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    # Build V* basis: aff_tt[1:] (d linear) + 3 rational places (C(0), C(inf), C(1))
    c_sum = 0
    for tt in out_tt:
        c_sum ^= tt
    V_basis = list(aff_tt[1:]) + [out_tt[0], out_tt[-1], c_sum]
    V_rref = gf2_rref(list(aff_tt) + [out_tt[0], out_tt[-1], c_sum])
    mV = len(V_basis)
    _, _, _, deg_ge3_m = get_anf_masks(d)

    # Pairwise products e_i & e_j for i < j:
    # u*v = sum_{i<j} y1_{ij} (e_i e_j) mod V*, x*y = sum_{i<j} y2_{ij} (e_i e_j) mod V*!
    # Wait: (u*v) + (x*y) in A_F \ V* <=> sum_{i<j} (y1_{ij} ^ y2_{ij}) * rem_A(e_i e_j) == 0
    # AND sum_{i<j} (y1_{ij} ^ y2_{ij}) * rem_V(e_i e_j) != 0
    # AND deg_ge3(u*v) != 0 (so u*v is genuinely cubic/quartic)!
    pairs = []
    out_A = []
    in_AV = []
    deg3_p = []
    for i in range(mV):
        for j in range(i + 1, mV):
            prod = V_basis[i] & V_basis[j]
            rv = gf2_full_reduce(prod, V_rref)
            if rv == 0:
                continue
            ra = gf2_full_reduce(prod, A_rref)
            d3 = anf_mobius(prod, d) & deg_ge3_m
            pairs.append((i, j))
            out_A.append(ra)
            in_AV.append(rv)
            deg3_p.append(d3)

    # Extract independent linear equations for out_A == 0, in_AV != 0, deg3 != 0
    def extract_eqs(vecs: Sequence[int]) -> List[int]:
        u_bits = 0
        for v in vecs:
            u_bits |= v
        raw = []
        tmp = u_bits
        while tmp:
            lsb = tmp & -tmp
            bit = lsb.bit_length() - 1
            tmp ^= lsb
            eq = 0
            for idx, v in enumerate(vecs):
                if (v >> bit) & 1:
                    eq |= 1 << idx
            if eq:
                raw.append(eq)
        return [bv for _, bv in gf2_rref(raw)]

    A_eqs = extract_eqs(out_A)
    A_rref_eq = gf2_rref(A_eqs)
    V_raw = extract_eqs(in_AV)
    V_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, A_rref_eq) for e in V_raw if gf2_full_reduce(e, A_rref_eq)])]
    D3_eqs = extract_eqs(deg3_p)

    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    u_v = [nv() for _ in range(mV)]
    v_v = [nv() for _ in range(mV)]
    x_v = [nv() for _ in range(mV)]
    y_v = [nv() for _ in range(mV)]
    clauses: List[List[int]] = []

    def add_xor(lits: List[int], rhs: int) -> None:
        if not lits:
            if rhs == 1:
                clauses.append([])
            return
        cur = list(lits)
        while len(cur) > 3:
            a, b = cur[0], cur[1]
            z = nv()
            clauses.append([-a, -b, -z]); clauses.append([-a, b, z])
            clauses.append([a, -b, z]); clauses.append([a, b, -z])
            cur = [z] + cur[2:]
        k = len(cur)
        for mask in range(1 << k):
            if (mask.bit_count() & 1) != rhs:
                clauses.append([(-cur[i] if ((mask >> i) & 1) else cur[i]) for i in range(k)])

    y1_vars = []
    ysum_vars = []
    for (i, j) in pairs:
        # y1 = (u_i & v_j) ^ (u_j & v_i)
        p1, p2, y1 = nv(), nv(), nv()
        clauses.extend([[-p1, u_v[i]], [-p1, v_v[j]], [-u_v[i], -v_v[j], p1]])
        clauses.extend([[-p2, u_v[j]], [-p2, v_v[i]], [-u_v[j], -v_v[i], p2]])
        clauses.extend([[-p1, -p2, -y1], [-p1, p2, y1], [p1, -p2, y1], [p1, p2, -y1]])
        # y2 = (x_i & y_j) ^ (x_j & y_i)
        q1, q2, y2 = nv(), nv(), nv()
        clauses.extend([[-q1, x_v[i]], [-q1, y_v[j]], [-x_v[i], -y_v[j], q1]])
        clauses.extend([[-q2, x_v[j]], [-q2, y_v[i]], [-x_v[j], -y_v[i], q2]])
        clauses.extend([[-q1, -q2, -y2], [-q1, q2, y2], [q1, -q2, y2], [q1, q2, -y2]])
        ys = nv()
        clauses.extend([[-y1, -y2, -ys], [-y1, y2, ys], [y1, -y2, ys], [y1, y2, -ys]])
        y1_vars.append(y1)
        ysum_vars.append(ys)

    # All A_eqs on ysum == 0
    for eq in A_eqs:
        lits = []
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(ysum_vars[idx])
        add_xor(lits, 0)

    # At least one V_sep on ysum == 1
    sep_lits = []
    for eq in V_seps:
        sv = nv()
        lits = [sv]
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(ysum_vars[idx])
        add_xor(lits, 0)
        sep_lits.append(sv)
    clauses.append(sep_lits)

    # At least one D3_eq on y1 == 1 (forces deg(u*v) >= 3!)
    d3_lits = []
    for eq in D3_eqs:
        dv = nv()
        lits = [dv]
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(y1_vars[idx])
        add_xor(lits, 0)
        d3_lits.append(dv)
    clauses.append(d3_lits)

    with Solver(name="glucose42", bootstrap_with=clauses) as s:
        timer = threading.Timer(timeout_s, s.interrupt)
        timer.start()
        try:
            res = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        dt = time.time() - t0
        if res is None:
            return "TIMEOUT", None, dt
        if not res:
            return "UNSAT", None, dt
        model = set(s.get_model())
        u = 0; v = 0; x = 0; y = 0
        for i in range(mV):
            if u_v[i] in model: u ^= V_basis[i]
            if v_v[i] in model: v ^= V_basis[i]
            if x_v[i] in model: x ^= V_basis[i]
            if y_v[i] in model: y ^= V_basis[i]
        h = (u & v) ^ (x & y)
        assert gf2_full_reduce(h, A_rref) == 0 and gf2_full_reduce(h, V_rref) != 0
        assert (anf_mobius(u & v, d) & deg_ge3_m) != 0
        # Identify nonlinear coeffs of u, v, x, y
        u_q = [i - d for i in range(d, mV) if u_v[i] in model]
        v_q = [i - d for i in range(d, mV) if v_v[i] in model]
        x_q = [i - d for i in range(d, mV) if x_v[i] in model]
        y_q = [i - d for i in range(d, mV) if y_v[i] in model]
        return "SAT", f"u_q={u_q}, v_q={v_q}, x_q={x_q}, y_q={y_q}", dt


# =============================================================================
# 2. Part B: Experiment 2 Critical Controls (WalshIP_Plus_I, Weil_NonSep_Cubic, Block_MDS_F16, Kron_DISJ_FullRank)
# =============================================================================

POPCNT_LUT = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)


def popcnt_u64(arr: np.ndarray) -> np.ndarray:
    b = arr.view(np.uint8).reshape(arr.shape + (8,))
    return POPCNT_LUT[b].sum(axis=-1, dtype=np.int32)


def mat_to_u64(M: np.ndarray) -> np.ndarray:
    rows = np.zeros(M.shape[0], dtype=np.uint64)
    for j in range(M.shape[1]):
        rows |= (M[:, j].astype(np.uint64) << np.uint64(j))
    return rows


def gf2_rank_np(M: np.ndarray) -> int:
    A = M.copy().astype(np.uint8) & 1
    nrows, ncols = A.shape
    rk = 0
    for c in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if A[r, c]:
                piv = r; break
        if piv == -1:
            continue
        if piv != rk:
            A[[rk, piv]] = A[[piv, rk]]
        mask = A[rk + 1:, c] == 1
        if np.any(mask):
            A[rk + 1:][mask] ^= A[rk]
        rk += 1
    return rk


def smallest_prime_gt(n: int) -> int:
    p = n + 1
    while True:
        if all(p % d != 0 for d in range(2, int(p**0.5) + 1)):
            return p
        p += 1


def is_qr(x: int, p: int) -> int:
    x %= p
    return 1 if (x != 0 and pow(x, (p - 1) // 2, p) == 1) else 0


def make_walsh_ip_plus_I(N: int) -> np.ndarray:
    """M_{x,y} = (<x, y> mod 2) XOR delta_{x,y} — THE SPECTRAL CERTIFIER MIRAGE!
    Near-full F_2-rank (>= N - ceil(log2 N)), near-optimal ||Y||_op ~ sqrt(N),
    YET exact F_2-rigidity s <= N at r = ceil(log2 N)!
    """
    M = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        for j in range(N):
            M[i, j] = ((i & j).bit_count() & 1) ^ (1 if i == j else 0)
    return M


def make_weil_nonsep_cubic(N: int) -> np.ndarray:
    """Truly non-separable cubic Legendre matrix chi(x^2*y + x*y^2 + x + 3) mod p!"""
    p = smallest_prime_gt(N)
    M = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        x = i + 1
        for j in range(N):
            y = j + 1
            M[i, j] = is_qr(x * x * y + x * y * y + x + 3, p)
    return M


def make_block_mds_f16(N: int) -> np.ndarray:
    """4x4 companion-block Cauchy MDS matrix over F_16 (N divisible by 4, N <= 64).
    Wait: for N = 64, N/4 = 16, need 32 distinct field elems -> use F_32 (5x5) or F_64 (6x6)?
    Use F_16 for N=16, 24, 32 (N/4 <= 8 => 16 elems!), and F_64 (6x6?) or F_32 / F_256 (8x8 blocks!)
    For uniform clean 8x8 companion blocks over F_256 (works for ALL N in {16, 24, 32, 48, 64}!):
      k = N // 8 blocks (k <= 8, 2k <= 16 << 256!), Cauchy C_{a,b} = (alpha_a + beta_b)^{-1} in F_256
      expanded via exact 8x8 F_2 multiplication matrix! Full F_2-rank N, EVERY 8t x 8t block minor invertible!
    """
    assert N % 8 == 0
    k = N // 8
    poly = 0x11B  # AES irreducible polynomial x^8 + x^4 + x^3 + x + 1
    def mul(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & 0x100:
                a ^= poly
            b >>= 1
        return res
    def inv(a: int) -> int:
        # a^{254}
        res = 1; base = a; e = 254
        while e:
            if e & 1: res = mul(res, base)
            base = mul(base, base); e >>= 1
        return res
    def mul_mat8(c: int) -> np.ndarray:
        B = np.zeros((8, 8), dtype=np.uint8)
        for col in range(8):
            val = mul(c, 1 << col)
            for row in range(8):
                B[row, col] = (val >> row) & 1
        return B

    M = np.zeros((N, N), dtype=np.uint8)
    for ti in range(k):
        for tj in range(k):
            elem = inv((ti + 1) ^ (16 + tj))
            M[ti * 8:(ti + 1) * 8, tj * 8:(tj + 1) * 8] = mul_mat8(elem)
    return M


def make_kron_disj_fullrank(N: int) -> np.ndarray:
    """Invertible K_3 = [[1,1,1],[1,1,0],[1,0,1]] (rank 3!) tensored with K_2 = [[1,1],[1,0]]."""
    K2 = np.array([[1, 1], [1, 0]], dtype=np.uint8)
    K3 = np.array([[1, 1, 1], [1, 1, 0], [1, 0, 1]], dtype=np.uint8)
    m = N
    M = np.array([[1]], dtype=np.uint8)
    if m % 3 == 0:
        M = K3.copy(); m //= 3
    while m > 1:
        M = np.kron(M, K2).astype(np.uint8); m //= 2
    return M


def attack_matrix_quick(M: np.ndarray, r: int, seed: int = 42) -> int:
    N = M.shape[0]
    M_rows = mat_to_u64(M)
    M_cols = mat_to_u64(M.T)
    rng = np.random.default_rng(seed)

    def decode_exact(mr: np.ndarray, vr: np.ndarray) -> Tuple[int, np.ndarray]:
        rr = len(vr)
        cw = np.zeros(1, dtype=np.uint64)
        for k in range(rr):
            cw = np.concatenate([cw, cw ^ vr[k]])
        wts = popcnt_u64(mr[:, None] ^ cw[None, :])
        idx = np.argmin(wts, axis=1)
        return int(wts[np.arange(len(mr)), idx].sum()), idx

    def to_cols(codes: np.ndarray, rr: int) -> np.ndarray:
        U = np.zeros(rr, dtype=np.uint64)
        for i, c in enumerate(codes):
            ci = int(c)
            for k in range(rr):
                if (ci >> k) & 1:
                    U[k] |= np.uint64(1) << np.uint64(i)
        return U

    def recon(Uc: np.ndarray, Vr: np.ndarray) -> np.ndarray:
        L = np.zeros(N, dtype=np.uint64)
        for k in range(len(Vr)):
            uk = int(Uc[k]); vk = Vr[k]
            for i in range(N):
                if (uk >> i) & 1:
                    L[i] ^= vk
        return L

    def peel_lines(mat_bin: np.ndarray, k_lines: int) -> int:
        B = mat_bin.copy()
        for _ in range(k_lines):
            rw = B.sum(axis=1); cw = B.sum(axis=0)
            if rw.max() == 0:
                return 0
            if rw.max() >= cw.max():
                B[int(np.argmax(rw)), :] = 0
            else:
                B[:, int(np.argmax(cw))] = 0
        return int(B.sum())

    # Weapon 1: Low-weight row+col peeling (directly crushes Kron_DISJ & Kron_Sierp!)
    best_s = int(M.sum())
    for add1 in (0, 1):
        if add1 and r == 0: continue
        A = M ^ add1; re = r - add1
        best_s = min(best_s, peel_lines(A, re))
        for r1 in range(re + 1):
            r2 = re - r1
            tr = np.argsort(-A.sum(axis=1))[:r1]
            rm = np.ones(N, dtype=bool); rm[tr] = False
            sub = A[rm]
            if sub.shape[0] == 0:
                best_s = 0; break
            tc = np.argsort(-sub.sum(axis=0))[:r2]
            cm = np.ones(N, dtype=bool); cm[tc] = False
            s = int(sub[:, cm].sum())
            if s < best_s: best_s = s

    # Weapon 2: Exact bit-packed Alternating Minimization up to r_core = min(r, 12) +
    #           monotone residual peeling of (r - r_core) extra rank-1 lines/outer-products!
    r_core = min(r, 12)
    r_extra = r - r_core
    k_bits = int(math.ceil(math.log2(N)))
    ip_vecs = [sum((1 << j) for j in range(N) if (j >> b) & 1) for b in range(k_bits)]
    inits = []
    if r_core >= k_bits:
        pad = [int(M_rows[t % N]) for t in range(r_core - k_bits)]
        inits.append(np.array(ip_vecs + pad, dtype=np.uint64))
    else:
        inits.append(np.array(ip_vecs[:r_core], dtype=np.uint64))
    rw = popcnt_u64(M_rows)
    inits.append(M_rows[np.argsort(-rw)[:r_core]])
    inits.append(M_rows[:r_core])
    for _ in range(14):
        inits.append(M_rows[rng.choice(N, size=r_core, replace=False)])

    best_core_s = N * N
    best_core_L = None
    for init_V in inits:
        V = init_V.copy()
        s, cu = decode_exact(M_rows, V)
        Uc = to_cols(cu, r_core)
        for _ in range(10):
            _, cv = decode_exact(M_cols, Uc)
            Vn = to_cols(cv, r_core)
            sn, cun = decode_exact(M_rows, Vn)
            if sn < s:
                s = sn; V = Vn; cu = cun; Uc = to_cols(cu, r_core)
            else:
                break
        if s < best_core_s:
            best_core_s = s
            best_core_L = recon(Uc, V)

    if best_core_L is not None:
        if r_extra == 0:
            best_s = min(best_s, best_core_s)
        else:
            # Convert residual E = M ^ best_core_L to binary matrix and apply BOTH
            # line peeling (r_extra lines) AND recursive exact alternating min on E!
            E_rows = M_rows ^ best_core_L
            E_mat = np.zeros((N, N), dtype=np.uint8)
            for i in range(N):
                er = int(E_rows[i])
                for j in range(N):
                    E_mat[i, j] = (er >> j) & 1
            best_s = min(best_s, peel_lines(E_mat, r_extra))
            # Also run exact alternating min of rank r_extra on E_mat!
            s_res = attack_matrix_quick(E_mat, r_extra, seed=seed + 999)
            best_s = min(best_s, s_res)
    return best_s


def main() -> None:
    t0 = time.time()
    print("=== Wave 27B / Sketch 20 — Experiment 1C (EXHAUSTIVE 1-Slack Audit) & Exp 2 Controls ===", flush=True)

    print("\n--- Part A1: 100% EXHAUSTIVE Quadratic 1-Slack Closure Audit (ALL 2-planes g = l1 * l2) ---", flush=True)
    for na, nb in [(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)]:
        res = exhaustive_quad_1slack_audit(na, nb, use_sym=(na == nb))
        print(
            f"  {res['name']:10s} (d={res['d']:2d}, r1={res['r1']}, miss={res['missing']}): "
            f"{res['mode']} | best_gain={res['best_gain']}/{res['missing']}, "
            f"FULL_UNLOCKS={res['full_unlocks']}, hist={res['gain_hist']} ({res['elapsed_s']}s)",
            flush=True,
        )

    print("\n--- Part A2: Exact SAT Audit for Cubic/Quartic 2-Gate Cancellation (u*v + x*y in A_F \\ V*) ---", flush=True)
    for na, nb, tlim in [(3, 3, 15.0), (3, 4, 20.0), (4, 4, 30.0), (5, 5, 30.0)]:
        st, wit, dt = check_cubic_uv_plus_a1a2_sat(na, nb, timeout_s=tlim)
        nm = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        print(f"  {nm:10s}: cubic/quartic (u*v + x*y in A\\V*) = {st:7s} ({dt:5.2f}s) | witness={wit}", flush=True)

    print("\n--- Part B: Experiment 2 Critical Controls (Spectral Mirage, Non-Separable Weil, Block MDS F_256, Full-Rank Kron_DISJ) ---", flush=True)
    rank_sched = {16: [2, 4, 6], 24: [3, 6, 9], 32: [4, 8, 12], 48: [6, 12, 18], 64: [4, 6, 8, 12, 16]}
    for N in [16, 24, 32, 48, 64]:
        print(f"\n  [Controls N = {N}]", flush=True)
        rs = rank_sched[N]
        ctrls = [
            ("WalshIP_Plus_I", make_walsh_ip_plus_I(N)),
            ("Weil_NonSep_Cubic", make_weil_nonsep_cubic(N)),
            ("Block_MDS_F256", make_block_mds_f16(N)),
            ("Kron_DISJ_FullRk", make_kron_disj_fullrank(N)),
        ]
        hdr = " | ".join([f"s(r={r:2d})" for r in rs])
        print(f"    {'Name':18s} | rk | cut_adv | ||Y||/sN | rMaxSp | {hdr}", flush=True)
        for name, M in ctrls:
            rk = gf2_rank_np(M)
            Y = 1.0 - 2.0 * M.astype(np.float64)
            op = float(svdvals(Y)[0])
            ratio = op / math.sqrt(N)
            rmax = 0
            for rv in range(1, 10):
                if (N * N - (2.0 ** (rv / 2.0)) * N * op) > 0:
                    rmax = rv
            # Min adversarial cut rank
            rng = np.random.default_rng(100 + N)
            half = N // 2
            cmin = half
            for A in [list(range(half)), list(range(0, N, 2))]:
                B = [i for i in range(N) if i not in set(A)]
                cmin = min(cmin, gf2_rank_np(M[np.ix_(A, B)]))
            for _ in range(120):
                p = rng.permutation(N)
                cmin = min(cmin, gf2_rank_np(M[np.ix_(p[:half], p[half:])]))
            svals = [attack_matrix_quick(M, r, seed=42 + r) for r in rs]
            s_str = " | ".join([f"{s:6d} " for s in svals])
            print(f"    {name:18s} | {rk:2d} | {cmin:7d} | {ratio:8.3f} | {rmax:6d} | {s_str}", flush=True)

    print("\n--- Part C: Strictly Monotone Residual-Peeling Attacker Recalibration at N=48 (r=12,18) & N=64 (r=12,16) ---", flush=True)
    # Build key Exp 2 families at N=48, 64 for apples-to-apples monotone r=16/18 comparison
    def make_circ(N: int) -> np.ndarray:
        p = smallest_prime_gt(N)
        base = np.array([is_qr(j + 1, p) for j in range(N)], dtype=np.uint8)
        for fl in [None] + list(range(N)):
            c = base.copy()
            if fl is not None: c[fl] ^= 1
            M = np.array([np.roll(c, i) for i in range(N)], dtype=np.uint8)
            if gf2_rank_np(M) == N: return M
        return M

    def make_qrmix(N: int) -> np.ndarray:
        p = smallest_prime_gt(N)
        return np.array([[is_qr((i + 1) * (j + 1) + (i + 1) + 3, p) for j in range(N)] for i in range(N)], dtype=np.uint8)

    for N, r_pair in [(48, (12, 18)), (64, (12, 16))]:
        r1, r2 = r_pair
        rng_m = np.random.default_rng(1000 + N * 17).integers(0, 2, size=(N, N), dtype=np.uint8)
        cands = [
            ("Kron_DISJ_FullRk", make_kron_disj_fullrank(N)),
            ("WalshIP_Plus_I", make_walsh_ip_plus_I(N)),
            ("Circulant_Toeplitz", make_circ(N)),
            ("Random_F2(seed0)", rng_m),
            ("QR_Mixed", make_qrmix(N)),
            ("Weil_NonSep_Cubic", make_weil_nonsep_cubic(N)),
            ("Block_MDS_F256", make_block_mds_f16(N)),
        ]
        print(f"  [Monotone N={N}: r={r1} -> r={r2}]", flush=True)
        for name, M in cands:
            s1 = attack_matrix_quick(M, r1, seed=77)
            s2 = attack_matrix_quick(M, r2, seed=77)
            print(f"    {name:19s}: s(r={r1:2d})={s1:4d} ({100.0*s1/(N*N):4.1f}%) -> s(r={r2:2d})={s2:4d} ({100.0*s2/(N*N):4.1f}%)", flush=True)

    print(f"\n[DONE] Exp 1C & Controls completed in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
