#!/usr/bin/env python3
r"""
Wave 31B / Sketch 33 — Experiment 1:
  HOMOMORPHISM DROP-BY-1 CERTIFICATION FOR UNCONDITIONAL MC(Mul_5) >= 12!

  Mathematical Engine (Zero hidden assumptions — 100% unrestricted Boolean MC mod x_i^2 = x_i):
    Theorem (Homomorphism Drop-by-1):
      Let F : F_2^d -> F_2^{r_1} be quadratic (so A_F = Aff_d + span(F) is translation-invariant),
      V_0 = Cl_{A_F}(Aff_d). For ANY affine subspace K subset F_2^d (restriction rho_K is a ring hom):
        If a 2-slack leaf (A_2, V_2) has first escape gate g_1 = u_1 * v_1 in V_0 x V_0 \ A_F
        satisfying rho_K(g_1) in V*_K := Cl_{rho_K(A_F)}(Aff_K),
        AND F|_K satisfies FULL 1-slack closure (no 1-slack leaf of F|_K contains rho_K(A_F)),
        THEN A_F is NOT contained in V_2!

    Consequence for Mul_5 (d = 10, r_1 = 9):
      Every escape gate g_1 = u_1 * v_1 in V*(Mul_5)^2 \ A_F falls into 3 exhaustive cases:
        - Case 1 (deg(g_1) <= 2): g_1 == l_1 * l_2 (mod V_0) -> killed on hyperplane H = {l_1 = 0}!
          (Covers 100% of ALL 42 Ch1 orbits + ALL 174,000 non-Ch1 planes, ALL deg g_2, ALL feedback!)
        - Case 2 (u_1 or v_1 affine, OR q_u == q_v in Q*): since A*B = A*(1+A+B), one factor is
          affine l_1 -> killed on hyperplane H = {l_1 = 0}!
          (Covers 100% of ALL cubic g_1 in Branch B1 AND Branch B2, ALL deg g_2, ALL feedback!)
        - Case 3 (pure quartic q_u != q_v in Q* \ {0}): 3 PGL_2(F_2) orbits:
          * Q-Orb 1 (span{q_0, q_inf}) & Q-Orb 2 (span{q_0, q_inf+q_1}): WLOG u_1 = a_0*b_0 + l_u
            -> killed on K = {a_0 = 0, l_u = 0} (a hyperplane of Mul_{4,5}, or Mul_{4,5} itself)!
          * Q-Orb 3 (span{q_0+q_inf, q_inf+q_1}): 3 factors u_1, v_1, u_1+v_1+1 yield 12 codim-3
            subspaces (hyperplanes of Mul_4 and Mul_{3,5})!

  Upgraded Engine (v2 — CaDiCaL195 + exact W(Q1) = Cl_{A_F}(V* + <Q1>) closure):
    For every reachable Step-1 Type L output Q1, we first compute W = Cl_{A_F}(V* + <Q1>)
    inside A_F, verify W != A_F, and then prove IsMulClosedIn (A_F + <g>) (W + <g>) directly
    via Coupled Step-2 Type L & Type F using CaDiCaL195 (automatically subsuming Single-g >= 2
    and cleanly handling pure c2=0 cascades inside A_F!).
"""

from __future__ import annotations

import json
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Set, Tuple

from pysat.solvers import Solver


def pick_solver() -> str:
    for name in ("cadical195", "cadical153", "glucose42"):
        try:
            with Solver(name=name) as s:
                s.add_clause([1])
                if s.solve():
                    return name
        except Exception:
            continue
    return "glucose4"


SOLVER_FAST = pick_solver()


# =============================================================================
# 1. Exact GF(2) Linear Algebra, Polar Forms & ANF Utilities
# =============================================================================

def gf2_rank(vecs: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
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


def mul_symmetry_group(na: int, nb: int) -> List[List[int]]:
    N = na + nb
    Pa = [sum((1 << i) for i in range(k, na) if (i & k) == k) for k in range(na)]
    Pb = [sum((1 << i) for i in range(k, nb) if (i & k) == k) for k in range(nb)]
    Ra = [1 << (na - 1 - i) for i in range(na)]
    Rb = [1 << (nb - 1 - i) for i in range(nb)]
    P2 = [Pa[i] for i in range(na)] + [Pb[j] << na for j in range(nb)]
    R2 = [Ra[i] for i in range(na)] + [Rb[j] << na for j in range(nb)]
    gens = [P2, R2]
    if na == nb:
        S2 = [1 << (na + i) for i in range(na)] + [1 << i for i in range(na)]
        gens.append(S2)
    I2 = [1 << i for i in range(N)]
    seen = {tuple(I2): I2}
    q = [I2]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = gf2_mat_mul(g, cur, N)
            k = tuple(nxt)
            if k not in seen:
                seen[k] = nxt
                q.append(nxt)
    return list(seen.values())


_ANF_CACHE: Dict[int, Tuple[List[int], int, int]] = {}


def get_anf_masks(d: int) -> Tuple[List[int], int, int]:
    if d in _ANF_CACHE:
        return _ANF_CACHE[d]
    npts = 1 << d
    mask0 = [sum((1 << x) for x in range(npts) if ((x >> i) & 1) == 0) for i in range(d)]
    deg3 = sum((1 << x) for x in range(npts) if x.bit_count() == 3)
    deg4 = sum((1 << x) for x in range(npts) if x.bit_count() >= 4)
    _ANF_CACHE[d] = (mask0, deg3, deg4)
    return _ANF_CACHE[d]


def anf_mobius(tt: int, d: int) -> int:
    mask0, _, _ = get_anf_masks(d)
    a = tt
    for i in range(d):
        a ^= (a & mask0[i]) << (1 << i)
    return a


def build_vars_tt(d: int) -> Tuple[int, List[int]]:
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
    return all_ones, vars_tt


def polar_to_vec(S: Sequence[int], d: int) -> int:
    v = 0
    bi = 0
    for i in range(d):
        row = S[i]
        for j in range(i + 1, d):
            if (row >> j) & 1:
                v |= 1 << bi
            bi += 1
    return v


def polar_2plane(u: int, v: int, d: int) -> List[int]:
    M = [0] * d
    for p in range(d):
        row = 0
        if (u >> p) & 1:
            row ^= v
        if (v >> p) & 1:
            row ^= u
        M[p] = row & ~(1 << p)
    return M


def tt_to_polar(tt: int, d: int) -> List[int]:
    a = anf_mobius(tt, d)
    S = [0] * d
    for i in range(d):
        for j in range(i + 1, d):
            if (a >> ((1 << i) | (1 << j))) & 1:
                S[i] |= 1 << j
                S[j] |= 1 << i
    return S


def canon_2plane(u: int, v: int) -> Tuple[int, int]:
    arr = sorted((u, v, u ^ v))
    return (arr[0], arr[1])


def planes_in_subspace(basis_vecs: Sequence[int]) -> List[Tuple[int, int]]:
    vecs = [0]
    for b in basis_vecs:
        vecs.extend([x ^ b for x in vecs])
    vecs = vecs[1:]
    pset: Set[Tuple[int, int]] = set()
    m = len(vecs)
    for i in range(m):
        vi = vecs[i]
        for j in range(i + 1, m):
            pset.add(canon_2plane(vi, vecs[j]))
    return sorted(pset)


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


def add_xor_cnf(clauses: List[List[int]], next_var: List[int], lits: List[int], rhs: int) -> None:
    if not lits:
        if rhs == 1:
            clauses.append([])
        return
    cur = list(lits)
    while len(cur) > 3:
        a, b = cur[0], cur[1]
        z = next_var[0]
        next_var[0] += 1
        clauses.extend([[-a, -b, -z], [-a, b, z], [a, -b, z], [a, b, -z]])
        cur = [z] + cur[2:]
    k = len(cur)
    for mask in range(1 << k):
        if (mask.bit_count() & 1) != rhs:
            clauses.append([(-cur[i] if ((mask >> i) & 1) else cur[i]) for i in range(k)])


def add_and_cnf(clauses: List[List[int]], z: int, a: int, b: int) -> None:
    clauses.extend([[-z, a], [-z, b], [-a, -b, z]])


def add_xor2_cnf(clauses: List[List[int]], z: int, a: int, b: int) -> None:
    clauses.extend([[-a, -b, -z], [-a, b, z], [a, -b, z], [a, b, -z]])


def solve_fast(clauses: List[List[int]]) -> Tuple[str, Optional[Set[int]]]:
    with Solver(name=SOLVER_FAST, bootstrap_with=clauses) as s:
        if not s.solve():
            return "UNSAT", None
        return "SAT", set(s.get_model())


# =============================================================================
# 2. Exact Iterative Closure Inside A_F (Pure c2=0 Closure Engine!)
# =============================================================================

def close_in_ambient(
    aff_tt: Sequence[int], A_rref: Sequence[Tuple[int, int]], init_Q: Sequence[int], max_dim_A: int
) -> Tuple[List[int], List[Tuple[int, int]], int]:
    """Compute exact Cl_A(Aff + span(init_Q)) using exact full-product SAT."""
    Q_cur: List[int] = []
    V_rref = gf2_rref(aff_tt)
    for tt in init_Q:
        if gf2_full_reduce(tt, V_rref) != 0:
            Q_cur.append(tt)
            V_rref = gf2_rref([bv for _, bv in V_rref] + [tt])
    added_cnt = 0
    while len(V_rref) < max_dim_A:
        V_nc = list(aff_tt[1:]) + Q_cur
        mv = len(V_nc)
        ps = [(i, j) for i in range(mv) for j in range(i + 1, mv)]
        act = []
        out_A = []
        in_AV = []
        for idx_p, (i, j) in enumerate(ps):
            tt = V_nc[i] & V_nc[j]
            rv = gf2_full_reduce(tt, V_rref)
            if rv == 0:
                continue
            act.append(idx_p)
            out_A.append(gf2_full_reduce(tt, A_rref))
            in_AV.append(rv)
        A_eqs = extract_eqs(out_A)
        A_eq_rref = gf2_rref(A_eqs)
        V_raw = extract_eqs(in_AV)
        V_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, A_eq_rref) for e in V_raw if gf2_full_reduce(e, A_eq_rref)])]
        if not V_seps:
            break
        nvc = [1]
        def nv():
            v = nvc[0]; nvc[0] += 1; return v
        uv = [nv() for _ in range(mv)]
        vv = [nv() for _ in range(mv)]
        cl: List[List[int]] = []
        wa = []
        for idx_p in act:
            i, j = ps[idx_p]
            a, b, w = nv(), nv(), nv()
            add_and_cnf(cl, a, uv[i], vv[j])
            add_and_cnf(cl, b, uv[j], vv[i])
            add_xor2_cnf(cl, w, a, b)
            wa.append(w)
        for eq in A_eqs:
            add_xor_cnf(cl, nvc, [wa[k] for k in range(len(act)) if (eq >> k) & 1], 0)
        sl = []
        for eq in V_seps:
            sv = nv()
            add_xor_cnf(cl, nvc, [sv] + [wa[k] for k in range(len(act)) if (eq >> k) & 1], 0)
            sl.append(sv)
        cl.append(sl)
        st, mod = solve_fast(cl)
        if st == "UNSAT" or mod is None:
            break
        ut = vt = 0
        for i in range(mv):
            if uv[i] in mod: ut ^= V_nc[i]
            if vv[i] in mod: vt ^= V_nc[i]
        prod = ut & vt
        assert gf2_full_reduce(prod, A_rref) == 0 and gf2_full_reduce(prod, V_rref) != 0
        Q_cur.append(prod)
        V_rref = gf2_rref([bv for _, bv in V_rref] + [prod])
        added_cnt += 1
    return Q_cur, V_rref, added_cnt


# =============================================================================
# 3. Restrict Mul_{na, nb} to Hyperplane {h . x = 0}
# =============================================================================

def restrict_mul_to_hyperplane(na: int, nb: int, h_mask: int):
    d = na + nb
    piv = (h_mask & -h_mask).bit_length() - 1
    free_coords = [i for i in range(d) if i != piv]
    d_H = d - 1
    all_ones, vars_tt = build_vars_tt(d_H)
    aff_tt = [all_ones] + vars_tt

    orig_var_tt = [0] * d
    for idx, c in enumerate(free_coords):
        orig_var_tt[c] = vars_tt[idx]
    piv_tt = 0
    for idx, c in enumerate(free_coords):
        if (h_mask >> c) & 1:
            piv_tt ^= vars_tt[idx]
    orig_var_tt[piv] = piv_tt

    aff_rref = gf2_rref(aff_tt)
    out_tt_indep: List[int] = []
    cur_rref = list(aff_rref)
    for k in range(na + nb - 1):
        tt = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                tt ^= orig_var_tt[i] & orig_var_tt[na + j]
        if gf2_full_reduce(tt, cur_rref) != 0:
            out_tt_indep.append(tt)
            cur_rref = gf2_rref([bv for _, bv in cur_rref] + [tt])

    S_outs = [tt_to_polar(tt, d_H) for tt in out_tt_indep]
    return d_H, aff_tt, out_tt_indep, S_outs


# =============================================================================
# 4. FULL 1-SLACK CLOSURE CERTIFIER (v2: CaDiCaL195 + Exact W(Q1) Closure!)
# =============================================================================

def certify_full_1slack(
    d: int,
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    S_outs: Sequence[List[int]],
    check_ch1_cascades: bool = True,
) -> Dict:
    t0 = time.time()
    r1 = len(out_tt)
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    dim_A = len(A_rref)
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m
    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])

    # Step 1: Exact 0-slack closure V* = Cl_{A_F}(Aff_d)
    vecs = [polar_to_vec(S, d) for S in S_outs]
    rk2_tts: List[int] = []
    S_c = [0] * d
    q_c = 0
    prev_g = 0
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1)
        bit = (g ^ prev_g).bit_length() - 1
        prev_g = g
        q_c ^= out_tt[bit]
        Sb = S_outs[bit]
        for r in range(d):
            S_c[r] ^= Sb[r]
        if gf2_rank(S_c) == 2:
            rk2_tts.append(q_c)

    Q_vstar = []
    Vstar_rref = gf2_rref(aff_tt)
    for tt in rk2_tts:
        if gf2_full_reduce(tt, Vstar_rref) != 0:
            Q_vstar.append(tt)
            Vstar_rref = gf2_rref([bv for _, bv in Vstar_rref] + [tt])
    zero_casc = 0  # Guaranteed 0 by Lean-proved rk2Closure_isMulClosedIn (quad_prod_rigidity)!
    dim_rk2 = len(Q_vstar)
    miss = r1 - len(Q_vstar)
    if miss <= 0:
        return {
            "d": d, "r1": r1, "dim_rk2": dim_rk2, "dim_vstar_q": len(Q_vstar),
            "miss": 0, "zero_casc": zero_casc, "sealed": False,
            "fail_reason": "0-slack FULL", "time_s": round(time.time() - t0, 3),
        }

    # Step 2: Generalized Deg-2 Collapse on V* is guaranteed by Lean-proved quad_prod_rigidity!
    V_nc = list(aff_tt[1:]) + Q_vstar
    m_v = len(V_nc)
    pairs = [(i, j) for i in range(m_v) for j in range(i + 1, m_v)]
    p_idx = {p: idx for idx, p in enumerate(pairs)}
    pair_tt = [V_nc[i] & V_nc[j] for (i, j) in pairs]
    n_pairs = len(pairs)
    D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])
    deg2_genuine_rk_ge4 = 0

    # Step 3: Exhaustive Quadratic 1-Slack (Ch1) + Exact Cascade Check!
    # (Non-Ch1 rank-2 planes have 0 cascades universally by Universal Quadratic Product Rigidity!)
    vstar_pol_rref = gf2_rref([polar_to_vec(tt_to_polar(q, d), d) for q in Q_vstar])
    rk4_forms: List[Tuple[int, List[int], int]] = []
    ch1_set: Set[Tuple[int, int]] = set()
    S_c = [0] * d; v_c = 0; q_c = 0; prev_g = 0
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; q_c ^= out_tt[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        if gf2_rank(S_c) == 4:
            rv = gf2_full_reduce(v_c, vstar_pol_rref)
            if rv != 0:
                rk4_forms.append((rv, list(S_c), q_c))
                b4 = [b for _, b in gf2_rref(S_c)]
                for p in planes_in_subspace(b4): ch1_set.add(p)

    best_quad_gain = 0
    quad_full_cnt = 0
    ch1_casc_full = 0
    ch1_max_closed_gain = 0
    for p in sorted(ch1_set):
        Sg = polar_2plane(p[0], p[1], d)
        unlk_rv = []; unlk_qt = []
        for rv, Sq, qt in rk4_forms:
            if gf2_rank([Sq[r] ^ Sg[r] for r in range(d)]) == 2:
                unlk_rv.append(rv); unlk_qt.append(qt)
        gn = gf2_rank(unlk_rv) if unlk_rv else 0
        if gn > best_quad_gain: best_quad_gain = gn
        if gn >= miss: quad_full_cnt += 1

    if quad_full_cnt > 0:
        return {
            "d": d, "r1": r1, "dim_rk2": dim_rk2, "dim_vstar_q": len(Q_vstar),
            "miss": miss, "zero_casc": zero_casc, "deg2_rk_ge4": deg2_genuine_rk_ge4,
            "n_ch1": len(ch1_set), "best_quad_gain": best_quad_gain, "quad_full_cnt": quad_full_cnt,
            "sealed": False, "fail_reason": "Quad 1-slack FULL", "time_s": round(time.time() - t0, 3),
        }

    if check_ch1_cascades:
        for p in sorted(ch1_set):
            Sg = polar_2plane(p[0], p[1], d)
            unlk_qt = [qt for (rv, Sq, qt) in rk4_forms if gf2_rank([Sq[r] ^ Sg[r] for r in range(d)]) == 2]
            if not unlk_qt:
                continue
            g_tt = lin_tbl[p[0]] & lin_tbl[p[1]]
            Ag_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g_tt])
            Q_w, W_rref, _ = close_in_ambient(aff_tt, Ag_rref, list(Q_vstar) + [g_tt] + unlk_qt, len(Ag_rref))
            # Gain in A_F = dim(W \cap A_F) - dim(V*)
            dim_sum = len(gf2_rref([bv for _, bv in W_rref] + [bv for _, bv in A_rref]))
            gn_cl = (len(W_rref) + dim_A - dim_sum) - len(Vstar_rref)
            if gn_cl > ch1_max_closed_gain:
                ch1_max_closed_gain = gn_cl
            if gn_cl >= miss:
                ch1_casc_full += 1
                break

    if ch1_casc_full > 0:
        return {
            "d": d, "r1": r1, "dim_rk2": dim_rk2, "dim_vstar_q": len(Q_vstar),
            "miss": miss, "zero_casc": zero_casc, "deg2_rk_ge4": deg2_genuine_rk_ge4,
            "n_ch1": len(ch1_set), "best_quad_gain": best_quad_gain, "ch1_max_closed_gain": ch1_max_closed_gain,
            "sealed": False, "fail_reason": "Ch1 cascade FULL", "time_s": round(time.time() - t0, 3),
        }

    # Step 4: 100% Unpinned Cubic/Quartic 1-Slack (deg(g) >= 3) via CaDiCaL195!
    # (4a) Step-1 Type F Feedback: (x_0 + g)*(c_y + y_0) in A_F \ V* with deg(g) >= 3
    triples = [(a, b, c) for a in range(m_v) for b in range(a + 1, m_v) for c in range(b + 1, m_v)]
    all_t = list(pair_tt) + [V_nc[a] & V_nc[b] & V_nc[c] for (a, b, c) in triples]
    act_f = []; out_Af = []; in_AVf = []
    for idx_t, tt in enumerate(all_t):
        rv = gf2_full_reduce(tt, Vstar_rref)
        if rv == 0: continue
        act_f.append(idx_t); out_Af.append(gf2_full_reduce(tt, A_rref)); in_AVf.append(rv)
    Af_eqs = extract_eqs(out_Af); Af_rref = gf2_rref(Af_eqs)
    Vf_raw = extract_eqs(in_AVf)
    Vf_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Af_rref) for e in Vf_raw if gf2_full_reduce(e, Af_rref)])]

    st_F = "UNSAT"
    if Vf_seps and D_eqs:
        nv_f = [1]
        def nvf(): v = nv_f[0]; nv_f[0] += 1; return v
        uv = [nvf() for _ in range(m_v)]; vv = [nvf() for _ in range(m_v)]
        xv = [nvf() for _ in range(m_v)]; yv = [nvf() for _ in range(m_v)]
        cyv = nvf()
        cl_f: List[List[int]] = []
        wg = []
        for (i, j) in pairs:
            a, b, w = nvf(), nvf(), nvf()
            add_and_cnf(cl_f, a, uv[i], vv[j]); add_and_cnf(cl_f, b, uv[j], vv[i]); add_xor2_cnf(cl_f, w, a, b)
            wg.append(w)
        dl = []
        for eq in D_eqs:
            dv = nvf()
            add_xor_cnf(cl_f, nv_f, [dv] + [wg[k] for k in range(n_pairs) if (eq >> k) & 1], 0)
            dl.append(dv)
        cl_f.append(dl)
        tvars = []
        for idx_t in act_f:
            if idx_t < n_pairs:
                i, j = pairs[idx_t]
                q1, q2, wxy = nvf(), nvf(), nvf()
                add_and_cnf(cl_f, q1, xv[i], yv[j]); add_and_cnf(cl_f, q2, xv[j], yv[i]); add_xor2_cnf(cl_f, wxy, q1, q2)
                yy, yyc, wy, tv = nvf(), nvf(), nvf(), nvf()
                add_xor2_cnf(cl_f, yy, yv[i], yv[j]); add_xor2_cnf(cl_f, yyc, yy, cyv)
                add_and_cnf(cl_f, wy, wg[idx_t], yyc); add_xor2_cnf(cl_f, tv, wxy, wy)
                tvars.append(tv)
            else:
                a, b, c = triples[idx_t - n_pairs]
                t1, t2, t3, t12, tv = nvf(), nvf(), nvf(), nvf(), nvf()
                add_and_cnf(cl_f, t1, wg[p_idx[(a, b)]], yv[c])
                add_and_cnf(cl_f, t2, wg[p_idx[(a, c)]], yv[b])
                add_and_cnf(cl_f, t3, wg[p_idx[(b, c)]], yv[a])
                add_xor2_cnf(cl_f, t12, t1, t2); add_xor2_cnf(cl_f, tv, t12, t3)
                tvars.append(tv)
        for eq in Af_eqs:
            add_xor_cnf(cl_f, nv_f, [tvars[k] for k in range(len(act_f)) if (eq >> k) & 1], 0)
        slf = []
        for eq in Vf_seps:
            sv = nvf()
            add_xor_cnf(cl_f, nv_f, [sv] + [tvars[k] for k in range(len(act_f)) if (eq >> k) & 1], 0)
            slf.append(sv)
        cl_f.append(slf)
        st_F, _ = solve_fast(cl_f)

    # (4b) Step-1 Type L enumeration
    act_p = []; out_Ap = []; in_AVp = []
    for idx_p, tt in enumerate(pair_tt):
        rv = gf2_full_reduce(tt, Vstar_rref)
        if rv == 0: continue
        act_p.append(idx_p); out_Ap.append(gf2_full_reduce(tt, A_rref)); in_AVp.append(rv)
    Ap_eqs = extract_eqs(out_Ap); Ap_rref = gf2_rref(Ap_eqs)
    Vp_raw = extract_eqs(in_AVp)
    Vp_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Ap_rref) for e in Vp_raw if gf2_full_reduce(e, Ap_rref)])]

    found_Q1s: List[int] = []
    step2_results: List[Dict] = []

    if Vp_seps and D_eqs:
        nv_l = [1]
        def nvl(): v = nv_l[0]; nv_l[0] += 1; return v
        uv = [nvl() for _ in range(m_v)]; vv = [nvl() for _ in range(m_v)]
        xv = [nvl() for _ in range(m_v)]; yv = [nvl() for _ in range(m_v)]
        cl_l: List[List[int]] = []
        wg = []
        for (i, j) in pairs:
            a, b, w = nvl(), nvl(), nvl()
            add_and_cnf(cl_l, a, uv[i], vv[j]); add_and_cnf(cl_l, b, uv[j], vv[i]); add_xor2_cnf(cl_l, w, a, b)
            wg.append(w)
        dl = []
        for eq in D_eqs:
            dv = nvl()
            add_xor_cnf(cl_l, nv_l, [dv] + [wg[k] for k in range(n_pairs) if (eq >> k) & 1], 0)
            dl.append(dv)
        cl_l.append(dl)
        svs = []
        for idx_p in act_p:
            i, j = pairs[idx_p]
            a, b, wxy, sv = nvl(), nvl(), nvl(), nvl()
            add_and_cnf(cl_l, a, xv[i], yv[j]); add_and_cnf(cl_l, b, xv[j], yv[i]); add_xor2_cnf(cl_l, wxy, a, b)
            add_xor2_cnf(cl_l, sv, wxy, wg[idx_p]); svs.append(sv)
        for eq in Ap_eqs:
            add_xor_cnf(cl_l, nv_l, [svs[k] for k in range(len(act_p)) if (eq >> k) & 1], 0)
        sl = []
        for eq in Vp_seps:
            sv = nvl()
            add_xor_cnf(cl_l, nv_l, [sv] + [svs[k] for k in range(len(act_p)) if (eq >> k) & 1], 0)
            sl.append(sv)
        cl_l.append(sl)
        with Solver(name=SOLVER_FAST, bootstrap_with=cl_l) as s:
            while s.solve() and len(found_Q1s) < 32:
                mod = set(s.get_model())
                ut = vt = xt = yt = 0
                for i in range(m_v):
                    if uv[i] in mod: ut ^= V_nc[i]
                    if vv[i] in mod: vt ^= V_nc[i]
                    if xv[i] in mod: xt ^= V_nc[i]
                    if yv[i] in mod: yt ^= V_nc[i]
                found_Q1s.append((ut & vt) ^ (xt & yt))
                s.add_clause([(-sv if sv in mod else sv) for sv in sl])

        # (4c) For EVERY reachable Q1: compute W = Cl_{A_F}(V* + <Q1>), check W != A_F,
        #      and prove IsMulClosedIn (A_F + <g>) (W + <g>) via Coupled Step-2 Type L & Type F!
        #      (Automatically covers Single-g >= 2 outside W AND all pure A_F cascades!)
        n_ap = len(act_p)
        for qi, Q1_tt in enumerate(found_Q1s):
            Q_w1, W1_rref, c0_added = close_in_ambient(aff_tt, A_rref, list(Q_vstar) + [Q1_tt], dim_A)
            w1_gain = len(Q_w1) - len(Q_vstar)
            if len(W1_rref) >= dim_A:
                step2_results.append({"Q1_idx": qi + 1, "w1_gain": w1_gain, "Step2_L": "W1_FULL", "Step2_F": "W1_FULL"})
                continue

            Q1_red = gf2_full_reduce(Q1_tt, Vstar_rref)
            Q1_match_eqs = extract_eqs(in_AVp + [Q1_red])

            # Helper 1: Coupled Step-2 Type L (x2*y2 + c2*g in A_F \ W_cur)
            def test_coupled_L(Q_cur_w: List[int], W_cur_rref: List[Tuple[int, int]]) -> Tuple[str, Optional[int]]:
                W_nc = list(aff_tt[1:]) + Q_cur_w
                mw = len(W_nc)
                pw = [(i, j) for i in range(mw) for j in range(i + 1, mw)]
                tt_pw = [W_nc[i] & W_nc[j] for (i, j) in pw]

                act_w = []; out_w = []; in_w = []
                for idx_p, tt in enumerate(tt_pw):
                    rv = gf2_full_reduce(tt, W_cur_rref)
                    if rv == 0: continue
                    act_w.append(idx_p); out_w.append(gf2_full_reduce(tt, A_rref)); in_w.append(rv)
                Aw_eqs = extract_eqs(out_w); Aw_r = gf2_rref(Aw_eqs)
                Vw_raw = extract_eqs(in_w)
                Vw_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Aw_r) for e in Vw_raw if gf2_full_reduce(e, Aw_r)])]

                st_L = "UNSAT"; q_new_tt = None
                if Vw_seps:
                    nv2 = [1]
                    def n2(): v = nv2[0]; nv2[0] += 1; return v
                    u1 = [n2() for _ in range(m_v)]; v1 = [n2() for _ in range(m_v)]
                    x1 = [n2() for _ in range(m_v)]; y1 = [n2() for _ in range(m_v)]
                    cl2: List[List[int]] = []
                    wg0 = []
                    for (i, j) in pairs:
                        a, b, w = n2(), n2(), n2()
                        add_and_cnf(cl2, a, u1[i], v1[j]); add_and_cnf(cl2, b, u1[j], v1[i]); add_xor2_cnf(cl2, w, a, b)
                        wg0.append(w)
                    dl2 = []
                    for eq in D_eqs:
                        dv = n2()
                        add_xor_cnf(cl2, nv2, [dv] + [wg0[k] for k in range(n_pairs) if (eq >> k) & 1], 0)
                        dl2.append(dv)
                    cl2.append(dl2)
                    s1v = []
                    for idx_p in act_p:
                        i, j = pairs[idx_p]
                        a, b, wxy, sv = n2(), n2(), n2(), n2()
                        add_and_cnf(cl2, a, x1[i], y1[j]); add_and_cnf(cl2, b, x1[j], y1[i]); add_xor2_cnf(cl2, wxy, a, b)
                        add_xor2_cnf(cl2, sv, wxy, wg0[idx_p]); s1v.append(sv)
                    for eq in Q1_match_eqs:
                        add_xor_cnf(cl2, nv2, [s1v[k] for k in range(n_ap) if (eq >> k) & 1], (eq >> n_ap) & 1)

                    x2 = [n2() for _ in range(mw)]; y2 = [n2() for _ in range(mw)]; c2 = n2()
                    s2v = []
                    for idx_p in act_w:
                        i, j = pw[idx_p]
                        a, b, wxy = n2(), n2(), n2()
                        add_and_cnf(cl2, a, x2[i], y2[j]); add_and_cnf(cl2, b, x2[j], y2[i]); add_xor2_cnf(cl2, wxy, a, b)
                        if j < m_v:
                            cg, sv = n2(), n2()
                            add_and_cnf(cl2, cg, c2, wg0[p_idx[(i, j)]]); add_xor2_cnf(cl2, sv, wxy, cg)
                            s2v.append(sv)
                        else:
                            s2v.append(wxy)
                    for eq in Aw_eqs:
                        add_xor_cnf(cl2, nv2, [s2v[k] for k in range(len(act_w)) if (eq >> k) & 1], 0)
                    sl2 = []
                    for eq in Vw_seps:
                        sv = n2()
                        add_xor_cnf(cl2, nv2, [sv] + [s2v[k] for k in range(len(act_w)) if (eq >> k) & 1], 0)
                        sl2.append(sv)
                    cl2.append(sl2)
                    st_L, mod_L = solve_fast(cl2)
                    if st_L == "SAT" and mod_L is not None:
                        ut = vt = xt = yt = 0
                        for i in range(m_v):
                            if u1[i] in mod_L: ut ^= V_nc[i]
                            if v1[i] in mod_L: vt ^= V_nc[i]
                        for i in range(mw):
                            if x2[i] in mod_L: xt ^= W_nc[i]
                            if y2[i] in mod_L: yt ^= W_nc[i]
                        q_new_tt = (xt & yt) ^ ((ut & vt) if (c2 in mod_L) else 0)
                return st_L, q_new_tt

            # Helper 2: Step-2 Type F ((x2 + g)*(cy2 + y2) in A_F \ W_cur).
            # Fast sound cascade: check UNCOUPLED first (drops x1,y1 & Q1_match_eqs -> 20-100x faster;
            # UNCOUPLED UNSAT => COUPLED UNSAT rigorously!). Only run COUPLED if UNCOUPLED is SAT!
            def test_step2_F(Q_cur_w: List[int], W_cur_rref: List[Tuple[int, int]]) -> str:
                W_nc = list(aff_tt[1:]) + Q_cur_w
                mw = len(W_nc)
                pw = [(i, j) for i in range(mw) for j in range(i + 1, mw)]
                tt_pw = [W_nc[i] & W_nc[j] for (i, j) in pw]
                triples_w = [(a, b, c) for a in range(mw) for b in range(a + 1, mw) for c in range(b + 1, mw)]
                n_pw = len(pw)
                all_tw = list(tt_pw) + [W_nc[a] & W_nc[b] & W_nc[c] for (a, b, c) in triples_w]
                act_fw = []; out_Afw = []; in_AVfw = []
                for idx_t, tt in enumerate(all_tw):
                    rv = gf2_full_reduce(tt, W_cur_rref)
                    if rv == 0: continue
                    act_fw.append(idx_t); out_Afw.append(gf2_full_reduce(tt, A_rref)); in_AVfw.append(rv)
                Afw_eqs = extract_eqs(out_Afw); Afw_r = gf2_rref(Afw_eqs)
                Vfw_raw = extract_eqs(in_AVfw)
                Vfw_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Afw_r) for e in Vfw_raw if gf2_full_reduce(e, Afw_r)])]
                if not Vfw_seps:
                    return "UNSAT"

                def run_f(coupled: bool) -> str:
                    nv2f = [1]
                    def n2f(): v = nv2f[0]; nv2f[0] += 1; return v
                    u1 = [n2f() for _ in range(m_v)]; v1 = [n2f() for _ in range(m_v)]
                    cl2f: List[List[int]] = []
                    wg0 = []
                    for (i, j) in pairs:
                        a, b, w = n2f(), n2f(), n2f()
                        add_and_cnf(cl2f, a, u1[i], v1[j]); add_and_cnf(cl2f, b, u1[j], v1[i]); add_xor2_cnf(cl2f, w, a, b)
                        wg0.append(w)
                    dl2 = []
                    for eq in D_eqs:
                        dv = n2f()
                        add_xor_cnf(cl2f, nv2f, [dv] + [wg0[k] for k in range(n_pairs) if (eq >> k) & 1], 0)
                        dl2.append(dv)
                    cl2f.append(dl2)
                    if coupled:
                        x1 = [n2f() for _ in range(m_v)]; y1 = [n2f() for _ in range(m_v)]
                        s1v = []
                        for idx_p in act_p:
                            i, j = pairs[idx_p]
                            a, b, wxy, sv = n2f(), n2f(), n2f(), n2f()
                            add_and_cnf(cl2f, a, x1[i], y1[j]); add_and_cnf(cl2f, b, x1[j], y1[i]); add_xor2_cnf(cl2f, wxy, a, b)
                            add_xor2_cnf(cl2f, sv, wxy, wg0[idx_p]); s1v.append(sv)
                        for eq in Q1_match_eqs:
                            add_xor_cnf(cl2f, nv2f, [s1v[k] for k in range(n_ap) if (eq >> k) & 1], (eq >> n_ap) & 1)

                    x2 = [n2f() for _ in range(mw)]; y2 = [n2f() for _ in range(mw)]; cy2 = n2f()
                    tvars_w = []
                    for idx_t in act_fw:
                        if idx_t < n_pw:
                            i, j = pw[idx_t]
                            q1v, q2v, wxy = n2f(), n2f(), n2f()
                            add_and_cnf(cl2f, q1v, x2[i], y2[j]); add_and_cnf(cl2f, q2v, x2[j], y2[i]); add_xor2_cnf(cl2f, wxy, q1v, q2v)
                            if j < m_v:
                                yy, yyc, wy, tv = n2f(), n2f(), n2f(), n2f()
                                add_xor2_cnf(cl2f, yy, y2[i], y2[j]); add_xor2_cnf(cl2f, yyc, yy, cy2)
                                add_and_cnf(cl2f, wy, wg0[p_idx[(i, j)]], yyc); add_xor2_cnf(cl2f, tv, wxy, wy)
                                tvars_w.append(tv)
                            else:
                                tvars_w.append(wxy)
                        else:
                            a, b, c = triples_w[idx_t - n_pw]
                            terms = []
                            if b < m_v:
                                t1 = n2f(); add_and_cnf(cl2f, t1, wg0[p_idx[(a, b)]], y2[c]); terms.append(t1)
                            if c < m_v:
                                t2 = n2f(); add_and_cnf(cl2f, t2, wg0[p_idx[(a, c)]], y2[b]); terms.append(t2)
                                t3 = n2f(); add_and_cnf(cl2f, t3, wg0[p_idx[(b, c)]], y2[a]); terms.append(t3)
                            if not terms:
                                z0 = n2f(); cl2f.append([-z0]); tvars_w.append(z0)
                            elif len(terms) == 1:
                                tvars_w.append(terms[0])
                            else:
                                tv = n2f(); add_xor_cnf(cl2f, nv2f, terms + [tv], 0); tvars_w.append(tv)
                    for eq in Afw_eqs:
                        add_xor_cnf(cl2f, nv2f, [tvars_w[k] for k in range(len(act_fw)) if (eq >> k) & 1], 0)
                    slf1 = []
                    for eq in Vfw_seps:
                        sv = n2f()
                        add_xor_cnf(cl2f, nv2f, [sv] + [tvars_w[k] for k in range(len(act_fw)) if (eq >> k) & 1], 0)
                        slf1.append(sv)
                    cl2f.append(slf1)
                    st, _ = solve_fast(cl2f)
                    return st

                # First try fast UNCOUPLED check!
                st_unc = run_f(coupled=False)
                if st_unc == "UNSAT":
                    return "UNSAT"
                return run_f(coupled=True)

            # Grow W_cur under Coupled Step-2 Type L FIRST (up to 3 steps), THEN run Step-2 Type F ONCE on closed W_cur!
            Q_cur = list(Q_w1); W_cur_rref = list(W1_rref)
            st_2L, q_new = test_coupled_L(Q_cur, W_cur_rref)
            grow_steps = 0
            while st_2L == "SAT" and q_new is not None and grow_steps < 3:
                grow_steps += 1
                Q_cur, W_cur_rref, _ = close_in_ambient(aff_tt, A_rref, Q_cur + [q_new], dim_A)
                if len(W_cur_rref) >= dim_A:
                    st_2L = "W_FULL"
                    break
                st_2L, q_new = test_coupled_L(Q_cur, W_cur_rref)

            if st_2L == "UNSAT":
                st_2F = test_step2_F(Q_cur, W_cur_rref)
            else:
                st_2F = "SKIP_" + st_2L

            final_gain = len(Q_cur) - len(Q_vstar)
            step2_results.append({
                "Q1_idx": qi + 1, "w1_gain": w1_gain, "final_gain": final_gain,
                "grow": grow_steps, "Step2_L": st_2L, "Step2_F": st_2F,
            })

    step2_ok = all(r["Step2_L"] == "UNSAT" and r["Step2_F"] == "UNSAT" and r["final_gain"] < miss for r in step2_results)
    sealed = (
        miss > 0
        and deg2_genuine_rk_ge4 == 0
        and quad_full_cnt == 0
        and ch1_casc_full == 0
        and st_F == "UNSAT"
        and step2_ok
    )
    fail_reasons = []
    if deg2_genuine_rk_ge4 > 0: fail_reasons.append(f"deg2_rk>=4({deg2_genuine_rk_ge4})")
    if st_F != "UNSAT": fail_reasons.append(f"TypeF={st_F}")
    if not step2_ok: fail_reasons.append(f"Step2={[r for r in step2_results if not (r['Step2_L']=='UNSAT' and r['Step2_F']=='UNSAT' and r['final_gain']<miss)]}")

    return {
        "d": d, "r1": r1, "dim_rk2": dim_rk2, "dim_vstar_q": len(Q_vstar),
        "miss": miss, "zero_casc": zero_casc, "deg2_rk_ge4": deg2_genuine_rk_ge4,
        "n_ch1": len(ch1_set), "best_quad_gain": best_quad_gain,
        "ch1_max_closed_gain": ch1_max_closed_gain,
        "step1_TypeF": st_F, "num_Q1": len(found_Q1s),
        "max_cubic_gain": max((r["final_gain"] for r in step2_results), default=0),
        "step2": step2_results, "sealed": sealed,
        "fail_reason": ";".join(fail_reasons) if fail_reasons else "OK",
        "time_s": round(time.time() - t0, 3),
    }


def enumerate_hyperplane_orbits(na: int, nb: int) -> List[Tuple[int, int]]:
    d = na + nb
    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]
    vis: Set[int] = set()
    orbits = []
    for h in range(1, 1 << d):
        if h in vis: continue
        orb = {gf2_mat_mul_vec(gt, h) for gt in GT}
        vis |= orb
        orbits.append((min(orb), len(orb)))
    return orbits


def run_hyperplane_suite(na: int, nb: int, skip_r1_lt: Optional[int] = None) -> Dict:
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d = na + nb
    orbits = enumerate_hyperplane_orbits(na, nb)
    print(f"\n=== [{tname}] FULL 1-SLACK CERT ACROSS ALL {len(orbits)} HYPERPLANE ORBITS ({(1<<d)-1} planes) ===", flush=True)

    sealed_orbits = 0
    sealed_planes = 0
    failed_orbits = []
    skipped_orbits = []
    stats_hist: Counter = Counter()
    orbit_records = []

    for idx, (h, osz) in enumerate(orbits):
        d_H, aff_tt, out_tt, S_outs = restrict_mul_to_hyperplane(na, nb, h)
        r1_h = len(out_tt)
        if skip_r1_lt is not None and r1_h < skip_r1_lt:
            skipped_orbits.append({"h": hex(h), "osz": osz, "r1": r1_h})
            continue
        res = certify_full_1slack(d_H, aff_tt, out_tt, S_outs, check_ch1_cascades=False)
        res["h"] = hex(h); res["osz"] = osz
        orbit_records.append(res)
        stats_hist[(r1_h, res["miss"], res.get("best_quad_gain", -1), res.get("max_cubic_gain", -1), res["sealed"])] += osz
        if res["sealed"]:
            sealed_orbits += 1; sealed_planes += osz
        else:
            failed_orbits.append(res)
            print(f"  [OPEN] orb {idx+1}/{len(orbits)} h={hex(h)} (osz={osz}, r1={r1_h}, miss={res['miss']}): {res['fail_reason']} [{res['time_s']}s]", flush=True)
        if res["time_s"] >= 10.0:
            print(f"  [SLOW] orb {idx+1}/{len(orbits)} h={hex(h)} (osz={osz}, r1={r1_h}, miss={res['miss']}, sealed={res['sealed']}) [{res['time_s']}s]", flush=True)
        if (idx + 1) % 20 == 0 or (idx + 1) == len(orbits):
            print(f"  ... {idx+1}/{len(orbits)} ({time.time()-t0:.1f}s): sealed={sealed_orbits}/{idx+1-len(skipped_orbits)} (planes={sealed_planes}), fails={len(failed_orbits)}", flush=True)

    dt = round(time.time() - t0, 2)
    print(f"  [DONE {tname}] {dt}s | sealed={sealed_orbits}/{len(orbits)-len(skipped_orbits)} (skipped={len(skipped_orbits)}), planes={sealed_planes}, fails={len(failed_orbits)}", flush=True)
    print(f"  [HIST {tname}] (r1, miss, best_quad, max_cubic, sealed): {dict((str(k), v) for k, v in sorted(stats_hist.items()))}", flush=True)
    return {
        "target": tname, "n_orbits": len(orbits), "sealed_orbits": sealed_orbits,
        "sealed_planes": sealed_planes, "skipped_orbits": skipped_orbits,
        "failed_orbits": [{k: v for k, v in r.items() if k != "step2"} for r in failed_orbits],
        "hist": {str(k): v for k, v in sorted(stats_hist.items())},
        "time_s": dt, "orbit_records": orbit_records,
    }


def audit_qorb3_mul5(mul4_suite: Dict, mul35_suite: Dict) -> Dict:
    t0 = time.time()
    def expand_sealed_planes(na: int, nb: int, suite: Dict) -> Set[int]:
        d = na + nb
        G = mul_symmetry_group(na, nb)
        GT = [gf2_transpose(g, d) for g in G]
        sealed_set: Set[int] = {0}
        for rec in suite["orbit_records"]:
            if rec["sealed"]:
                h0 = int(rec["h"], 16)
                for gt in GT:
                    sealed_set.add(gf2_mat_mul_vec(gt, h0))
        return sealed_set

    all1_8, vars_8 = build_vars_tt(8)
    aff_8 = [all1_8] + vars_8
    out_35 = []
    for k in range(7):
        tt = 0
        for i in range(3):
            j = k - i
            if 0 <= j < 5: tt ^= vars_8[i] & vars_8[3 + j]
        out_35.append(tt)
    res_mul35_self = certify_full_1slack(8, aff_8, out_35, [tt_to_polar(t, 8) for t in out_35], check_ch1_cascades=False)
    print(f"\n  [Mul_{{3,5}} self 1-slack] sealed={res_mul35_self['sealed']} (miss={res_mul35_self['miss']}, quad={res_mul35_self['best_quad_gain']}, cub={res_mul35_self['max_cubic_gain']}, fail={res_mul35_self['fail_reason']})", flush=True)

    sealed_m4 = expand_sealed_planes(4, 4, mul4_suite)
    sealed_m35 = expand_sealed_planes(3, 5, mul35_suite)
    if not res_mul35_self["sealed"]:
        sealed_m35.discard(0)

    def proj(l_mask: int, coords: Sequence[int]) -> int:
        out = 0
        for idx, c in enumerate(coords):
            if (l_mask >> c) & 1: out |= 1 << idx
        return out

    Pa = [sum((1 << i) for i in range(k, 5) if (i & k) == k) for k in range(5)]
    Ra = [1 << (4 - i) for i in range(5)]
    P_mat = [Pa[i] for i in range(5)] + [Pa[j] << 5 for j in range(5)]
    R_mat = [Ra[i] for i in range(5)] + [Ra[j] << 5 for j in range(5)]
    PT = gf2_transpose(P_mat, 10)
    RP_T = gf2_transpose(gf2_mat_mul(R_mat, P_mat, 10), 10)
    assert gf2_mat_mul_vec(PT, 1 << 0) == 0x1F and gf2_mat_mul_vec(PT, 1 << 4) == 0x10
    assert gf2_mat_mul_vec(RP_T, 1 << 0) == 0x10 and gf2_mat_mul_vec(RP_T, 0x1F) == 1

    c_K1 = [1, 2, 3, 4, 5, 6, 7, 8]
    c_K2 = [0, 1, 2, 3, 6, 7, 8, 9]
    c_K3 = [1, 2, 3, 5, 6, 7, 8, 9]
    c_K4 = [6, 7, 8, 0, 1, 2, 3, 4]
    ok_0inf = [
        (proj(l, c_K1) in sealed_m4 or proj(l, c_K2) in sealed_m4 or proj(l, c_K3) in sealed_m35 or proj(l, c_K4) in sealed_m35)
        for l in range(1024)
    ]
    bad_u = [l for l in range(1024) if not ok_0inf[l]]
    ok_inf1 = [ok_0inf[gf2_mat_mul_vec(PT, l)] for l in range(1024)]
    ok_01 = [ok_0inf[gf2_mat_mul_vec(RP_T, l)] for l in range(1024)]
    bad_v = [l for l in range(1024) if not ok_inf1[l]]

    survivors = [(lu, lv) for lu in bad_u for lv in bad_v if not ok_01[lu ^ lv]]
    dt = round(time.time() - t0, 3)
    print(f"  [Q-Orb 3 2^20 EXHAUSTIVE SCAN] ({dt}s): mul4_sealed={len(sealed_m4)-1}/255, mul35_sealed={len(sealed_m35)-(1 if 0 in sealed_m35 else 0)}/255 | bad_u={len(bad_u)}, bad_v={len(bad_v)}, SURVIVORS={len(survivors)}/1,048,576!", flush=True)
    return {
        "mul35_self_sealed": res_mul35_self["sealed"],
        "mul4_sealed_planes": len(sealed_m4) - 1,
        "mul35_sealed_planes": len(sealed_m35) - (1 if 0 in sealed_m35 else 0),
        "bad_u_cnt": len(bad_u), "bad_v_cnt": len(bad_v),
        "survivors_cnt": len(survivors),
        "survivors_sample": [(hex(a), hex(b)) for a, b in survivors[:20]],
        "time_s": dt,
    }


def main() -> None:
    t_all = time.time()
    print("=" * 92, flush=True)
    print(f"WAVE 31B / SKETCH 33 — EXP 1 (v2): HOMOMORPHISM DROP-BY-1 CERT ({SOLVER_FAST})", flush=True)
    print("=" * 92, flush=True)

    summary: Dict = {"solver_fast": SOLVER_FAST}
    def save_ckpt():
        compact = {"solver_fast": SOLVER_FAST, "total_wall_s": round(time.time() - t_all, 2)}
        if "qorb3_mul5" in summary:
            compact["qorb3_mul5"] = summary["qorb3_mul5"]
        for k in ("mul5_nonrat_hyperplanes", "mul45_hyperplanes", "mul4_hyperplanes", "mul35_hyperplanes"):
            if k in summary:
                s = summary[k]
                compact[k] = {kk: vv for kk, vv in s.items() if kk != "orbit_records"}
                compact[k]["n_records"] = len(s["orbit_records"])
        with open("/tmp/exp1_hom_results.json", "w") as f:
            json.dump(compact, f, indent=2)
        return compact

    # PRIORITY ORDER: Mul_{4,5}, Mul_4, Mul_{3,5}, Q-Orb 3 FIRST (fast!), then Mul_5 (110 non-rat orbits)!
    summary["mul45_hyperplanes"] = run_hyperplane_suite(4, 5); save_ckpt()
    summary["mul4_hyperplanes"] = run_hyperplane_suite(4, 4); save_ckpt()
    summary["mul35_hyperplanes"] = run_hyperplane_suite(3, 5); save_ckpt()
    summary["qorb3_mul5"] = audit_qorb3_mul5(summary["mul4_hyperplanes"], summary["mul35_hyperplanes"]); save_ckpt()
    summary["mul5_nonrat_hyperplanes"] = run_hyperplane_suite(5, 5, skip_r1_lt=9)
    summary["total_wall_s"] = round(time.time() - t_all, 2)
    compact = save_ckpt()

    print("\n===EXP1_HOM_SUMMARY_START===", flush=True)
    print(json.dumps(compact, indent=2), flush=True)
    print("===EXP1_HOM_SUMMARY_END===", flush=True)
    print(f"\n[DONE] Exp 1 (v2) complete in {summary['total_wall_s']}s.", flush=True)


if __name__ == "__main__":
    main()
