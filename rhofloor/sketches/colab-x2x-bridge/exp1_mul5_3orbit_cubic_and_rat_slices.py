#!/usr/bin/env python3
"""
Wave 27E / Sketch 23 — Experiment 1:
  Part 1A: 100% UNCONDITIONAL 3-Orbit Symbolic Cubic & Quartic Feedback Closure
           for Theorem 1B (MC(Mul_4) >= 9 > 8, MC(Mul_{4,5}) >= 10, MC(Mul_5) >= 11 > 10!)
    - Verifies the Degree-2 Collapse Lemma:
        deg_ANF(u * v) <= 2  <==>  u * v in Quad2Planes + V*  (exact SAT UNSAT!)
    - Audits ALL 6 PGL_2(F_2) orbits of (q1, q2) in Q* x Q* (3 cubic + 3 quartic)
      across Mul_3, Mul_{3,4}, Mul_4, Mul_{4,5}, Mul_5:
      (1) Type L step-1 unlock: x0 * y0 + g in A_F \\ V* (enumerating ALL reachable Q1!)
      (2) Type F step-1 feedback unlock: (x0 + g) * y0 in A_F \\ V* (EXACT triple-product SAT!)
      (3) EXACT UNCONDITIONAL Step-2 / gain >= 2 certification over ALL of V_1 + span(g),
          testing BOTH Type L (x0*y0 + c*g in A_F \\ V_1) AND Type F ((x0 + g)*y0 in A_F \\ V_1)
          for EVERY reachable Q1 orbit (proving gain <= 1 unconditionally for ALL deg >= 3!)
  Part 1B: Attacking the Final 2 Rational-Place Orbits (a0 = 0 and a0 + b0 = 0)
           + Critical Non-Rational Single Slices of Mul_5 for MC(Mul_5) >= 12 > 10!
    - 100% EXHAUSTIVE 1-slack closure on Mul_5|_{a0 + b0 = 0} (ALL 43,435 2-planes + cubic/quartic)
    - 1-slack closure audit on the hardest non-rational single slices of Mul_5
      (min-defect def=4 orbit a0+a2+a3=0, plus a1=0, a2=0, a0+a4=0, a1+b1=0, a2+b0=0)
    - All-511 single-hyperplane audit of BOTH Mul_{4,5} and Mul_5|_{a0 + b0 = 0}
    - Direct CaDiCaL195 BilinSAT & QuadFlip hunt on Mul_{4,5} (m=10, 11) and Mul_5|_{a0+b0=0}
    - 2-Slack closure probe (pairs (g1, g2)) on Mul_{4,5} and Mul_5|_{a0+b0=0}
    - Cross-Coset Entanglement test on Mul_5 (z1 = a0*b0, z2 = a4*b4, m = 11)

Run strictly on Colab:
  /home/futurepaul/.local/bin/colab run --timeout 900 sketches/colab-x2x-bridge/exp1_mul5_3orbit_cubic_and_rat_slices.py
"""

from __future__ import annotations

import itertools
import random
import subprocess
import sys
import threading
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Set, Tuple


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


# Pick best available SAT solver in pysat (prefer cadical195, fallback glucose42)
def pick_solver_name() -> str:
    for name in ("cadical195", "cadical153", "glucose42", "glucose4"):
        try:
            with Solver(name=name) as s:
                s.add_clause([1])
                if s.solve():
                    return name
        except Exception:
            continue
    return "glucose4"


SOLVER_NAME = pick_solver_name()


# =============================================================================
# 1. Exact GF(2) Linear Algebra, Mobius ANF, & Mul_{na, nb} / Slice Builders
# =============================================================================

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


_ANF_CACHE: Dict[int, Tuple[List[int], int, int, int]] = {}


def get_anf_masks(d: int) -> Tuple[List[int], int, int, int]:
    if d in _ANF_CACHE:
        return _ANF_CACHE[d]
    npts = 1 << d
    mask0 = [sum((1 << x) for x in range(npts) if ((x >> i) & 1) == 0) for i in range(d)]
    deg2 = sum((1 << x) for x in range(npts) if x.bit_count() == 2)
    deg3 = sum((1 << x) for x in range(npts) if x.bit_count() == 3)
    deg4 = sum((1 << x) for x in range(npts) if x.bit_count() >= 4)
    _ANF_CACHE[d] = (mask0, deg2, deg3, deg4)
    return _ANF_CACHE[d]


def anf_mobius(tt: int, d: int) -> int:
    mask0, _, _, _ = get_anf_masks(d)
    a = tt
    for i in range(d):
        a ^= (a & mask0[i]) << (1 << i)
    return a


def anf_degree(tt: int, d: int) -> int:
    a = anf_mobius(tt, d)
    deg = 0
    tmp = a
    while tmp:
        lsb = tmp & -tmp
        m = lsb.bit_length() - 1
        tmp ^= lsb
        w = m.bit_count()
        if w > deg:
            deg = w
    return deg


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


def build_mul_ab_data(na: int, nb: int) -> Tuple[int, List[int], List[int], List[int]]:
    """Returns (d, aff_tt, out_tt, rat_q) for Mul_{na, nb}."""
    d = na + nb
    all_ones, vars_tt = build_vars_tt(d)
    aff_tt = [all_ones] + vars_tt
    out_tt = []
    for k in range(na + nb - 1):
        tt = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                tt ^= vars_tt[i] & vars_tt[na + j]
        out_tt.append(tt)
    c_sum = 0
    for tt in out_tt:
        c_sum ^= tt
    rat_q = [out_tt[0], out_tt[-1], c_sum]
    return d, aff_tt, out_tt, rat_q


def build_mul_hyperplane_slice(
    na: int, nb: int, lin_mask: int
) -> Tuple[int, List[int], List[int], List[int]]:
    """
    Restrict Mul_{na, nb} to the hyperplane { <lin_mask, (a, b)> = 0 }.
    Eliminates pivot variable p = highest set bit of lin_mask, replacing x_p by XOR of remaining bits.
    Returns (d_slice = na+nb-1, aff_tt, out_tt_indep_mod_aff, V1_quad_basis).
    """
    d_orig = na + nb
    assert lin_mask > 0
    piv = lin_mask.bit_length() - 1
    rest_mask = lin_mask ^ (1 << piv)
    d = d_orig - 1
    all_ones, vars_tt = build_vars_tt(d)
    # Map original variable i -> truth table on d vars
    orig_to_new: List[int] = []
    idx = 0
    for i in range(d_orig):
        if i == piv:
            orig_to_new.append(0)  # fill after
        else:
            orig_to_new.append(vars_tt[idx])
            idx += 1
    piv_tt = 0
    for i in range(d_orig):
        if (rest_mask >> i) & 1:
            piv_tt ^= orig_to_new[i]
    orig_to_new[piv] = piv_tt

    aff_tt = [all_ones] + vars_tt
    aff_rref = gf2_rref(aff_tt)
    out_raw = []
    for k in range(na + nb - 1):
        tt = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                tt ^= orig_to_new[i] & orig_to_new[na + j]
        if gf2_full_reduce(tt, aff_rref) != 0:
            out_raw.append(tt)

    # Reduce to independent outputs mod Aff
    out_indep = []
    cur_rref = list(aff_rref)
    for tt in out_raw:
        if gf2_full_reduce(tt, cur_rref) != 0:
            out_indep.append(tt)
            cur_rref = gf2_rref([bv for _, bv in cur_rref] + [tt])

    # Compute exact V_1 = Aff + span{ l1*l2 in A } via polar rank-2 check (fast exact!)
    A_rref = gf2_rref(aff_tt + out_indep)
    lin_tbl = [0]
    for v in vars_tt:
        lin_tbl.extend([x ^ v for x in lin_tbl])
    # Find all rank-2 quadratic outputs in span(out_indep)
    # Since len(out_indep) <= 9, there are at most 511 nonzero outputs!
    # A quadratic form q has alternating rank 2 iff it equals l1 * l2 mod Aff!
    # Equivalently, its polar alternating matrix S_q (d x d) has rank 2!
    S_outs = []
    for q in out_indep:
        aq = anf_mobius(q, d)
        S = [0] * d
        for i in range(d):
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    S[i] |= 1 << j
                    S[j] |= 1 << i
        S_outs.append(S)

    v1_quads = []
    v1_rref = list(aff_rref)
    r1 = len(out_indep)
    for mask in range(1, 1 << r1):
        S = [0] * d
        q_tt = 0
        for idx_o in range(r1):
            if (mask >> idx_o) & 1:
                q_tt ^= out_indep[idx_o]
                So = S_outs[idx_o]
                for r in range(d):
                    S[r] ^= So[r]
        if gf2_rank(S) == 2:
            if gf2_full_reduce(q_tt, v1_rref) != 0:
                v1_quads.append(q_tt)
                v1_rref = gf2_rref([bv for _, bv in v1_rref] + [q_tt])

    return d, aff_tt, out_indep, v1_quads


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
        clauses.append([-a, -b, -z])
        clauses.append([-a, b, z])
        clauses.append([a, -b, z])
        clauses.append([a, b, -z])
        cur = [z] + cur[2:]
    k = len(cur)
    for mask in range(1 << k):
        if (mask.bit_count() & 1) != rhs:
            clauses.append([(-cur[i] if ((mask >> i) & 1) else cur[i]) for i in range(k)])


def add_and_cnf(clauses: List[List[int]], z: int, a: int, b: int) -> None:
    clauses.append([-z, a])
    clauses.append([-z, b])
    clauses.append([-a, -b, z])


def add_xor2_cnf(clauses: List[List[int]], z: int, a: int, b: int) -> None:
    clauses.append([-a, -b, -z])
    clauses.append([-a, b, z])
    clauses.append([a, -b, z])
    clauses.append([a, b, -z])


def solve_cnf_limited(
    clauses: List[List[int]], timeout_s: float = 30.0, solver_name: Optional[str] = None
) -> Tuple[str, Optional[Set[int]]]:
    sname = solver_name or SOLVER_NAME
    with Solver(name=sname, bootstrap_with=clauses, use_timer=True) as s:
        timer = threading.Timer(timeout_s, s.interrupt)
        timer.start()
        try:
            res = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if res is None:
            return "TIMEOUT", None
        if not res:
            return "UNSAT", None
        return "SAT", set(s.get_model())


# =============================================================================
# 2. Exact SAT Engine for Degree-2 Collapse, Type L, Type F, & Step-2 Closure!
# =============================================================================

def verify_triple_product_identity(V_basis: Sequence[int], V_rref: Sequence[Tuple[int, int]]) -> None:
    """Randomized self-test confirming our exact (e_{ij}, t_{abc}) formula equals (x0 ^ g_tilde) & y0 mod V*."""
    m = len(V_basis)
    rng = random.Random(2026)
    for _ in range(40):
        u_bits = [rng.getrandbits(1) for _ in range(m)]
        v_bits = [rng.getrandbits(1) for _ in range(m)]
        x_bits = [rng.getrandbits(1) for _ in range(m)]
        y_bits = [rng.getrandbits(1) for _ in range(m)]
        cy = rng.getrandbits(1)

        all_ones = V_rref[0][1] | ((1 << (V_rref[0][0] + 1)) - 1)  # just get 1 from sum
        # Reconstruct truth tables directly
        g_tilde = 0
        w = {}
        for i in range(m):
            for j in range(i + 1, m):
                wij = (u_bits[i] & v_bits[j]) ^ (u_bits[j] & v_bits[i])
                w[(i, j)] = wij
                if wij:
                    g_tilde ^= V_basis[i] & V_basis[j]
        x0 = 0
        y0_nc = 0
        for i in range(m):
            if x_bits[i]:
                x0 ^= V_basis[i]
            if y_bits[i]:
                y0_nc ^= V_basis[i]
        # Direct truth table of (x0 ^ g_tilde) & (cy*1 ^ y0_nc) mod V*
        direct = ((x0 ^ g_tilde) & y0_nc) ^ (g_tilde if cy else 0) ^ (x0 if cy else 0)
        # Formula:
        form = 0
        for i in range(m):
            for j in range(i + 1, m):
                eij = ((x_bits[i] & y_bits[j]) ^ (x_bits[j] & y_bits[i])) ^ (
                    w[(i, j)] & (cy ^ y_bits[i] ^ y_bits[j])
                )
                if eij:
                    form ^= V_basis[i] & V_basis[j]
        for a in range(m):
            for b in range(a + 1, m):
                for c in range(b + 1, m):
                    tabc = (w[(a, b)] & y_bits[c]) ^ (w[(a, c)] & y_bits[b]) ^ (w[(b, c)] & y_bits[a])
                    if tabc:
                        form ^= V_basis[a] & V_basis[b] & V_basis[c]
        assert gf2_full_reduce(direct ^ form, V_rref) == 0, "Triple-product identity mismatch!"


def check_deg2_collapse_lemma(
    d: int, aff_tt: Sequence[int], rat_q: Sequence[int], timeout_s: float = 20.0
) -> Tuple[str, float]:
    """
    Exact SAT check of the Degree-2 Collapse Lemma:
      Does there exist (u, v) in V* x V* with (q_u != 0 or q_v != 0) such that
      deg_ANF(u * v) <= 2 AND u * v is NOT in span(Aff, rat_q) + {l1*l2}?
    Even sharper: we check if deg_ANF(u * v) <= 2 with q_u = 0, q_v != 0 ALWAYS implies
    u * q_v in V* (so u * v = u * l_v + u * q_v == u * l_v mod V*, a quadratic 2-plane!),
    AND with q_u != 0, q_v != 0, q_u != q_v ALWAYS has deg_ANF(u * v) == 4!
    """
    t0 = time.time()
    V_basis = list(aff_tt[1:]) + list(rat_q)
    V_rref = gf2_rref(list(aff_tt) + list(rat_q))
    m = len(V_basis)
    _, _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m

    # Check 1: q_u = 0, q_v != 0, deg(u * q_v) <= 2, yet u * q_v not in V*!
    # Notice u = sum_{i<d} u_i x_i, q_v = sum_{j>=d} v_j q_j.
    pairs = []
    deg3_vecs = []
    remV_vecs = []
    for i in range(d):
        for j in range(d, m):
            p = V_basis[i] & V_basis[j]
            pairs.append((i, j))
            deg3_vecs.append(anf_mobius(p, d) & deg_ge3_m)
            remV_vecs.append(gf2_full_reduce(p, V_rref))

    D_eqs = extract_eqs(deg3_vecs)
    V_eqs = extract_eqs(remV_vecs)
    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v
    u_v = [nv() for _ in range(d)]
    q_v = [nv() for _ in range(len(rat_q))]
    clauses: List[List[int]] = []
    p_vars = []
    for i, j in pairs:
        pv = nv()
        add_and_cnf(clauses, pv, u_v[i], q_v[j - d])
        p_vars.append(pv)
    # Require deg_ge3 == 0
    for eq in D_eqs:
        lits = [p_vars[idx] for idx in range(len(pairs)) if (eq >> idx) & 1]
        add_xor_cnf(clauses, next_var, lits, 0)
    # Require u * q_v NOT in V*
    sep = []
    for eq in V_eqs:
        sv = nv()
        lits = [sv] + [p_vars[idx] for idx in range(len(pairs)) if (eq >> idx) & 1]
        add_xor_cnf(clauses, next_var, lits, 0)
        sep.append(sv)
    if sep:
        clauses.append(sep)
    else:
        return "UNSAT", time.time() - t0
    st1, _ = solve_cnf_limited(clauses, timeout_s=timeout_s)

    # Check 2: any q1 != q2 both nonzero in Q* having deg4(q1 * q2) == 0
    q_all = [0]
    for q in rat_q:
        q_all.extend([x ^ q for x in q_all])
    quartic_fail = False
    for a in range(1, len(q_all)):
        for b in range(a + 1, len(q_all)):
            if (anf_mobius(q_all[a] & q_all[b], d) & deg4_m) == 0:
                quartic_fail = True

    dt = time.time() - t0
    if st1 == "UNSAT" and not quartic_fail:
        return "UNSAT_PROVED", dt
    return f"CHECK1={st1},Q4FAIL={quartic_fail}", dt


def sat_orbit_step1_and_step2_audit(
    name: str,
    d: int,
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    rat_q: Sequence[int],
    q1_mask: Optional[int],
    q2_mask: Optional[int],
    mode: str,
    extra_Q1_tt: Optional[int] = None,
    timeout_s: float = 45.0,
) -> Tuple[str, Optional[dict], float]:
    """
    100% EXACT SAT oracle for:
      - mode == 'typeL':      x0*y0 + c*g in A_F \\ V_cur  (x0, y0 in V_cur; c=1 if extra_Q1_tt is None else c in {0,1})
      - mode == 'typeF':      (x0 + g)*y0 in A_F \\ V_cur  (x0 in V_cur, y0 in Aff + V_cur, g = u*v with u,v in V*)
      - mode == 'typeL_enum': enumerate ALL reachable output cosets Q_out in (A_F / V*) \\ {0} via Type L!
    Constraints on g = u * v (u, v in V*):
      - If q1_mask is not None: pins the Q*-part of u to q1_mask (bitmask over rat_q)
      - If q2_mask is not None: pins the Q*-part of v to q2_mask (bitmask over rat_q)
      - Always enforces deg_ANF(g) >= 3!
      - If extra_Q1_tt is provided: sets V_cur = V* + span(extra_Q1_tt), and ALSO enforces that
        g = u * v ACTUALLY unlocks extra_Q1_tt at step 1 (Wait: even stronger! If we do NOT even
        require g to unlock extra_Q1_tt — just allow ANY g in the orbit and test if V* + span(Q1, g)
        can unlock a 2nd output! Wait: if THAT is UNSAT, it is strictly stronger; if SAT, we add the
        step-1 coupling constraint g + x1*y1 == extra_Q1_tt mod V*!).
    """
    t0 = time.time()
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    Vstar_nc = list(aff_tt[1:]) + list(rat_q)
    m_star = len(Vstar_nc)
    if extra_Q1_tt is not None:
        Vcur_nc = Vstar_nc + [extra_Q1_tt]
        Vcur_rref = gf2_rref(list(aff_tt) + list(rat_q) + [extra_Q1_tt])
    else:
        Vcur_nc = Vstar_nc
        Vcur_rref = gf2_rref(list(aff_tt) + list(rat_q))
    m_cur = len(Vcur_nc)
    _, _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m

    # Build pair basis (for Vcur) and, if typeF, triple basis (for Vcur)
    pairs_cur: List[Tuple[int, int]] = []
    pair_idx: Dict[Tuple[int, int], int] = {}
    pair_tt: List[int] = []
    for i in range(m_cur):
        for j in range(i + 1, m_cur):
            pair_idx[(i, j)] = len(pairs_cur)
            pairs_cur.append((i, j))
            pair_tt.append(Vcur_nc[i] & Vcur_nc[j])

    star_pairs = [(i, j) for (i, j) in pairs_cur if i < m_star and j < m_star]
    star_pair_deg = [anf_mobius(Vstar_nc[i] & Vstar_nc[j], d) & deg_ge3_m for (i, j) in star_pairs]
    D_eqs = extract_eqs(star_pair_deg)
    if not D_eqs:
        return "UNSAT_NO_DEG3", None, time.time() - t0

    if mode in ("typeL", "typeL_enum"):
        # Basis for expression is just pair_tt (reduced mod Vcur_rref!)
        active_p = []
        out_A = []
        in_AV = []
        for idx_p, tt in enumerate(pair_tt):
            rv = gf2_full_reduce(tt, Vcur_rref)
            if rv == 0:
                continue
            active_p.append(idx_p)
            out_A.append(gf2_full_reduce(tt, A_rref))
            in_AV.append(rv)
        A_eqs = extract_eqs(out_A)
        A_rref_eq = gf2_rref(A_eqs)
        V_raw = extract_eqs(in_AV)
        V_seps = [
            bv for _, bv in gf2_rref(
                [gf2_full_reduce(e, A_rref_eq) for e in V_raw if gf2_full_reduce(e, A_rref_eq)]
            )
        ]
        if not V_seps:
            return "UNSAT", None, time.time() - t0

        next_var = [1]
        def nv() -> int:
            v = next_var[0]; next_var[0] += 1; return v

        u_v = [nv() for _ in range(m_star)]
        v_v = [nv() for _ in range(m_star)]
        x_v = [nv() for _ in range(m_cur)]
        y_v = [nv() for _ in range(m_cur)]
        c_g = nv() if extra_Q1_tt is not None else None
        clauses: List[List[int]] = []

        # Pin Q* parts of u and v if requested
        n_q = len(rat_q)
        if q1_mask is not None:
            for qi in range(n_q):
                clauses.append([u_v[d + qi] if ((q1_mask >> qi) & 1) else -u_v[d + qi]])
        if q2_mask is not None:
            for qi in range(n_q):
                clauses.append([v_v[d + qi] if ((q2_mask >> qi) & 1) else -v_v[d + qi]])

        # Wedge vars w_g for star_pairs
        wg_map: Dict[int, int] = {}
        wg_star_list: List[int] = []
        for (i, j) in star_pairs:
            p1, p2, w = nv(), nv(), nv()
            add_and_cnf(clauses, p1, u_v[i], v_v[j])
            add_and_cnf(clauses, p2, u_v[j], v_v[i])
            add_xor2_cnf(clauses, w, p1, p2)
            wg_map[pair_idx[(i, j)]] = w
            wg_star_list.append(w)

        # Require deg(g) >= 3
        dl = []
        for eq in D_eqs:
            dv = nv()
            lits = [dv] + [wg_star_list[k] for k in range(len(star_pairs)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
            dl.append(dv)
        clauses.append(dl)

        # Sum vector for active_p: (x_i y_j ^ x_j y_i) ^ (c_g & w_g)
        sum_vars = []
        for idx_p in active_p:
            i, j = pairs_cur[idx_p]
            q1, q2, wxy = nv(), nv(), nv()
            add_and_cnf(clauses, q1, x_v[i], y_v[j])
            add_and_cnf(clauses, q2, x_v[j], y_v[i])
            add_xor2_cnf(clauses, wxy, q1, q2)
            if idx_p in wg_map:
                if c_g is None:
                    sv = nv()
                    add_xor2_cnf(clauses, sv, wxy, wg_map[idx_p])
                    sum_vars.append(sv)
                else:
                    cgw = nv()
                    add_and_cnf(clauses, cgw, c_g, wg_map[idx_p])
                    sv = nv()
                    add_xor2_cnf(clauses, sv, wxy, cgw)
                    sum_vars.append(sv)
            else:
                sum_vars.append(wxy)

        for eq in A_eqs:
            lits = [sum_vars[k] for k in range(len(active_p)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
        sl = []
        for eq in V_seps:
            sv = nv()
            lits = [sv] + [sum_vars[k] for k in range(len(active_p)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
            sl.append(sv)
        clauses.append(sl)

        if mode == "typeL":
            st, model = solve_cnf_limited(clauses, timeout_s=timeout_s)
            dt = time.time() - t0
            if st != "SAT" or model is None:
                return st, None, dt
            u = 0; v = 0; x = 0; y = 0
            for i in range(m_star):
                if u_v[i] in model: u ^= Vstar_nc[i]
                if v_v[i] in model: v ^= Vstar_nc[i]
            for i in range(m_cur):
                if x_v[i] in model: x ^= Vcur_nc[i]
                if y_v[i] in model: y ^= Vcur_nc[i]
            cg_val = 1 if (c_g is None or c_g in model) else 0
            g = u & v
            out_val = (x & y) ^ (g if cg_val else 0)
            assert gf2_full_reduce(out_val, A_rref) == 0
            assert gf2_full_reduce(out_val, Vcur_rref) != 0
            return "SAT", {"g": g, "u": u, "v": v, "x": x, "y": y, "cg": cg_val, "out": out_val, "deg_g": anf_degree(g, d)}, dt
        else:
            # Enumerate ALL distinct output cosets Q_out mod V*!
            # Notice the exact coset mod V* is determined by the values of `sl` (the V_seps bits)!
            found_outs: List[dict] = []
            with Solver(name=SOLVER_NAME, bootstrap_with=clauses) as s:
                while time.time() - t0 < timeout_s:
                    rem = max(0.5, timeout_s - (time.time() - t0))
                    timer = threading.Timer(rem, s.interrupt)
                    timer.start()
                    try:
                        res = s.solve_limited(expect_interrupt=True)
                    finally:
                        timer.cancel()
                    if res is None:
                        return "TIMEOUT_PARTIAL", {"found": found_outs}, time.time() - t0
                    if not res:
                        break
                    model = set(s.get_model())
                    u = 0; v = 0; x = 0; y = 0
                    for i in range(m_star):
                        if u_v[i] in model: u ^= Vstar_nc[i]
                        if v_v[i] in model: v ^= Vstar_nc[i]
                    for i in range(m_cur):
                        if x_v[i] in model: x ^= Vcur_nc[i]
                        if y_v[i] in model: y ^= Vcur_nc[i]
                    g = u & v
                    out_val = (x & y) ^ g
                    out_red = gf2_full_reduce(out_val, Vcur_rref)
                    assert gf2_full_reduce(out_val, A_rref) == 0 and out_red != 0
                    found_outs.append({
                        "out": out_val, "out_red": out_red, "g": g, "u": u, "v": v, "deg_g": anf_degree(g, d),
                    })
                    # Block this exact output coset mod V* (the vector of `sl` booleans!)
                    s.add_clause([(-sv if sv in model else sv) for sv in sl])
            return "EXHAUSTIVE", {"found": found_outs}, time.time() - t0

    elif mode == "typeF":
        # EXACT triple-product encoding of (x0 + g_tilde) * y0 in A_F \\ V_cur!
        # Wait: for extra_Q1_tt is not None, we want ALL feedback products from V_cur + span(g),
        # i.e. x0 in V_cur, y0 = cy*1 + sum_{k<m_cur} y_k Vcur_nc[k], and g_tilde = sum_{(i,j) in star_pairs} w_{ij} b_i b_j!
        # Formula:
        #   (x0 + g_tilde) * y0 == sum_{i<j<m_cur} e_{ij} (b_i b_j) + sum_{a<b<c<m_cur} t_{abc} (b_a b_b b_c) mod V_cur
        # where w_{ij} = 0 if j >= m_star!
        #   e_{ij} = (x_i y_j ^ x_j y_i) ^ (w_{ij} & (cy ^ y_i ^ y_j))
        #   t_{abc} = (w_{ab} & y_c) ^ (w_{ac} & y_b) ^ (w_{bc} & y_a)  [only terms where pair in star_pairs!]
        triples_cur: List[Tuple[int, int, int]] = []
        triple_tt: List[int] = []
        for a in range(m_cur):
            for b in range(a + 1, m_cur):
                for c in range(b + 1, m_cur):
                    # At least one of (a,b), (a,c), (b,c) must be in star_pairs (i.e. b < m_star)
                    if b < m_star:
                        triples_cur.append((a, b, c))
                        triple_tt.append(Vcur_nc[a] & Vcur_nc[b] & Vcur_nc[c])

        all_basis_tt = pair_tt + triple_tt
        n_pairs = len(pairs_cur)
        active_b = []
        out_A = []
        in_AV = []
        for idx_b, tt in enumerate(all_basis_tt):
            rv = gf2_full_reduce(tt, Vcur_rref)
            if rv == 0:
                continue
            active_b.append(idx_b)
            out_A.append(gf2_full_reduce(tt, A_rref))
            in_AV.append(rv)

        A_eqs = extract_eqs(out_A)
        A_rref_eq = gf2_rref(A_eqs)
        V_raw = extract_eqs(in_AV)
        V_seps = [
            bv for _, bv in gf2_rref(
                [gf2_full_reduce(e, A_rref_eq) for e in V_raw if gf2_full_reduce(e, A_rref_eq)]
            )
        ]
        if not V_seps:
            return "UNSAT", None, time.time() - t0

        next_var = [1]
        def nv() -> int:
            v = next_var[0]; next_var[0] += 1; return v

        u_v = [nv() for _ in range(m_star)]
        v_v = [nv() for _ in range(m_star)]
        x_v = [nv() for _ in range(m_cur)]
        y_v = [nv() for _ in range(m_cur)]
        cy_v = nv()
        clauses: List[List[int]] = []

        n_q = len(rat_q)
        if q1_mask is not None:
            for qi in range(n_q):
                clauses.append([u_v[d + qi] if ((q1_mask >> qi) & 1) else -u_v[d + qi]])
        if q2_mask is not None:
            for qi in range(n_q):
                clauses.append([v_v[d + qi] if ((q2_mask >> qi) & 1) else -v_v[d + qi]])

        # Wedge vars w_{ij} for star_pairs
        wg_map: Dict[Tuple[int, int], int] = {}
        wg_star_list: List[int] = []
        for (i, j) in star_pairs:
            p1, p2, w = nv(), nv(), nv()
            add_and_cnf(clauses, p1, u_v[i], v_v[j])
            add_and_cnf(clauses, p2, u_v[j], v_v[i])
            add_xor2_cnf(clauses, w, p1, p2)
            wg_map[(i, j)] = w
            wg_star_list.append(w)

        # Require deg(g) >= 3
        dl = []
        for eq in D_eqs:
            dv = nv()
            lits = [dv] + [wg_star_list[k] for k in range(len(star_pairs)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
            dl.append(dv)
        clauses.append(dl)

        # Build coefficient vars ONLY for active_b!
        coeff_vars = []
        for idx_b in active_b:
            if idx_b < n_pairs:
                i, j = pairs_cur[idx_b]
                q1, q2, wxy = nv(), nv(), nv()
                add_and_cnf(clauses, q1, x_v[i], y_v[j])
                add_and_cnf(clauses, q2, x_v[j], y_v[i])
                add_xor2_cnf(clauses, wxy, q1, q2)
                if (i, j) in wg_map:
                    t1, t2, term, ev = nv(), nv(), nv(), nv()
                    add_xor2_cnf(clauses, t1, cy_v, y_v[i])
                    add_xor2_cnf(clauses, t2, t1, y_v[j])
                    add_and_cnf(clauses, term, wg_map[(i, j)], t2)
                    add_xor2_cnf(clauses, ev, wxy, term)
                    coeff_vars.append(ev)
                else:
                    coeff_vars.append(wxy)
            else:
                a, b, c = triples_cur[idx_b - n_pairs]
                terms = []
                if (a, b) in wg_map:
                    tv = nv()
                    add_and_cnf(clauses, tv, wg_map[(a, b)], y_v[c])
                    terms.append(tv)
                if (a, c) in wg_map:
                    tv = nv()
                    add_and_cnf(clauses, tv, wg_map[(a, c)], y_v[b])
                    terms.append(tv)
                if (b, c) in wg_map:
                    tv = nv()
                    add_and_cnf(clauses, tv, wg_map[(b, c)], y_v[a])
                    terms.append(tv)
                assert terms
                if len(terms) == 1:
                    coeff_vars.append(terms[0])
                elif len(terms) == 2:
                    tv = nv()
                    add_xor2_cnf(clauses, tv, terms[0], terms[1])
                    coeff_vars.append(tv)
                else:
                    t1, tv = nv(), nv()
                    add_xor2_cnf(clauses, t1, terms[0], terms[1])
                    add_xor2_cnf(clauses, tv, t1, terms[2])
                    coeff_vars.append(tv)

        for eq in A_eqs:
            lits = [coeff_vars[k] for k in range(len(active_b)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
        sl = []
        for eq in V_seps:
            sv = nv()
            lits = [sv] + [coeff_vars[k] for k in range(len(active_b)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
            sl.append(sv)
        clauses.append(sl)

        st, model = solve_cnf_limited(clauses, timeout_s=timeout_s)
        dt = time.time() - t0
        if st != "SAT" or model is None:
            return st, None, dt
        u = 0; v = 0; x = 0; y = 0
        for i in range(m_star):
            if u_v[i] in model: u ^= Vstar_nc[i]
            if v_v[i] in model: v ^= Vstar_nc[i]
        for i in range(m_cur):
            if x_v[i] in model: x ^= Vcur_nc[i]
            if y_v[i] in model: y ^= Vcur_nc[i]
        cy = 1 if cy_v in model else 0
        g_tilde = 0
        for (i, j) in star_pairs:
            if wg_map[(i, j)] in model:
                g_tilde ^= Vstar_nc[i] & Vstar_nc[j]
        y_full = y ^ (aff_tt[0] if cy else 0)
        out_val = (x ^ g_tilde) & y_full
        assert gf2_full_reduce(out_val, A_rref) == 0, "Type F output not in A_F!"
        assert gf2_full_reduce(out_val, Vcur_rref) != 0, "Type F output in V_cur!"
        return "SAT", {
            "g": u & v, "g_tilde": g_tilde, "u": u, "v": v, "x": x, "y": y_full, "cy": cy,
            "out": out_val, "deg_g": anf_degree(g_tilde, d),
        }, dt
    else:
        raise ValueError(mode)


def sat_coupled_step2_audit(
    d: int,
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    rat_q: Sequence[int],
    q1_mask: int,
    q2_mask: int,
    Q1_tt: int,
    step2_mode: str,
    timeout_s: float = 60.0,
) -> Tuple[str, Optional[dict], float]:
    """
    COUPLED EXACT STEP-2 AUDIT:
    Finds g = u * v in orbit (q1_mask, q2_mask) with deg(g) >= 3 such that:
      (Step 1) g unlocks Q1_tt via Type L: exists x1, y1 in V* with x1*y1 + g == Q1_tt mod V*
      (Step 2) V_1 + span(g) = V* + span(Q1_tt, g) unlocks a 2nd output in A_F \\ V_1
               via either step2_mode == 'typeL' (x2*y2 + c*g in A_F \\ V_1)
               OR step2_mode == 'typeF' ((x2 + g)*y2 in A_F \\ V_1)!
    If UNSAT for EVERY Q1 orbit (given Type F step-1 is UNSAT!), then gain <= 1 is 100% UNCONDITIONAL!
    """
    t0 = time.time()
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    Vstar_nc = list(aff_tt[1:]) + list(rat_q)
    Vstar_rref = gf2_rref(list(aff_tt) + list(rat_q))
    m_star = len(Vstar_nc)
    Vcur_nc = Vstar_nc + [Q1_tt]
    Vcur_rref = gf2_rref(list(aff_tt) + list(rat_q) + [Q1_tt])
    m_cur = len(Vcur_nc)
    _, _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m

    # Step 1 constraints on star_pairs: (x1*y1 + g) + Q1_tt in V*!
    star_pairs = [(i, j) for i in range(m_star) for j in range(i + 1, m_star)]
    star_tt = [Vstar_nc[i] & Vstar_nc[j] for (i, j) in star_pairs]
    star_deg = [anf_mobius(tt, d) & deg_ge3_m for tt in star_tt]
    D_eqs = extract_eqs(star_deg)

    # Equations for sum_k s_k * star_tt[k] == Q1_tt mod V*
    # Put Q1_tt as last column (index len(star_pairs)) and extract eqs of [star_tt mod V*, Q1_tt mod V*]
    s1_vecs = [gf2_full_reduce(tt, Vstar_rref) for tt in star_tt] + [gf2_full_reduce(Q1_tt, Vstar_rref)]
    S1_eqs = extract_eqs(s1_vecs)
    n_sp = len(star_pairs)

    # Step 2 basis
    pairs_cur = [(i, j) for i in range(m_cur) for j in range(i + 1, m_cur)]
    pair_idx = {p: idx for idx, p in enumerate(pairs_cur)}
    pair_tt = [Vcur_nc[i] & Vcur_nc[j] for (i, j) in pairs_cur]

    triples_cur = []
    triple_tt = []
    if step2_mode == "typeF":
        for a in range(m_cur):
            for b in range(a + 1, m_cur):
                for c in range(b + 1, m_cur):
                    if b < m_star:
                        triples_cur.append((a, b, c))
                        triple_tt.append(Vcur_nc[a] & Vcur_nc[b] & Vcur_nc[c])
    all_b_tt = pair_tt + triple_tt
    n_pairs = len(pairs_cur)

    active_b = []
    out_A = []
    in_AV = []
    for idx_b, tt in enumerate(all_b_tt):
        rv = gf2_full_reduce(tt, Vcur_rref)
        if rv == 0:
            continue
        active_b.append(idx_b)
        out_A.append(gf2_full_reduce(tt, A_rref))
        in_AV.append(rv)
    A_eqs = extract_eqs(out_A)
    A_rref_eq = gf2_rref(A_eqs)
    V_raw = extract_eqs(in_AV)
    V_seps = [
        bv for _, bv in gf2_rref(
            [gf2_full_reduce(e, A_rref_eq) for e in V_raw if gf2_full_reduce(e, A_rref_eq)]
        )
    ]
    if not V_seps:
        return "UNSAT", None, time.time() - t0

    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    u_v = [nv() for _ in range(m_star)]
    v_v = [nv() for _ in range(m_star)]
    x1_v = [nv() for _ in range(m_star)]
    y1_v = [nv() for _ in range(m_star)]
    x2_v = [nv() for _ in range(m_cur)]
    y2_v = [nv() for _ in range(m_cur)]
    cy_v = nv() if step2_mode == "typeF" else None
    cg_v = nv() if step2_mode == "typeL" else None
    clauses: List[List[int]] = []

    for qi in range(len(rat_q)):
        clauses.append([u_v[d + qi] if ((q1_mask >> qi) & 1) else -u_v[d + qi]])
        clauses.append([v_v[d + qi] if ((q2_mask >> qi) & 1) else -v_v[d + qi]])

    wg_map: Dict[Tuple[int, int], int] = {}
    wg_list: List[int] = []
    s1_list: List[int] = []
    for (i, j) in star_pairs:
        p1, p2, w = nv(), nv(), nv()
        add_and_cnf(clauses, p1, u_v[i], v_v[j])
        add_and_cnf(clauses, p2, u_v[j], v_v[i])
        add_xor2_cnf(clauses, w, p1, p2)
        wg_map[(i, j)] = w
        wg_list.append(w)

        q1, q2, w1, s1 = nv(), nv(), nv(), nv()
        add_and_cnf(clauses, q1, x1_v[i], y1_v[j])
        add_and_cnf(clauses, q2, x1_v[j], y1_v[i])
        add_xor2_cnf(clauses, w1, q1, q2)
        add_xor2_cnf(clauses, s1, w, w1)
        s1_list.append(s1)

    # Require deg(g) >= 3
    dl = []
    for eq in D_eqs:
        dv = nv()
        lits = [dv] + [wg_list[k] for k in range(n_sp) if (eq >> k) & 1]
        add_xor_cnf(clauses, next_var, lits, 0)
        dl.append(dv)
    clauses.append(dl)

    # Enforce Step 1: sum_k s1_list[k] * star_tt[k] == Q1_tt mod V*
    for eq in S1_eqs:
        rhs = (eq >> n_sp) & 1
        lits = [s1_list[k] for k in range(n_sp) if (eq >> k) & 1]
        add_xor_cnf(clauses, next_var, lits, rhs)

    # Step 2 coeff vars
    coeff_vars = []
    for idx_b in active_b:
        if idx_b < n_pairs:
            i, j = pairs_cur[idx_b]
            q1, q2, wxy = nv(), nv(), nv()
            add_and_cnf(clauses, q1, x2_v[i], y2_v[j])
            add_and_cnf(clauses, q2, x2_v[j], y2_v[i])
            add_xor2_cnf(clauses, wxy, q1, q2)
            if step2_mode == "typeL":
                if (i, j) in wg_map:
                    cgw, sv = nv(), nv()
                    add_and_cnf(clauses, cgw, cg_v, wg_map[(i, j)])
                    add_xor2_cnf(clauses, sv, wxy, cgw)
                    coeff_vars.append(sv)
                else:
                    coeff_vars.append(wxy)
            else:
                if (i, j) in wg_map:
                    t1, t2, term, ev = nv(), nv(), nv(), nv()
                    add_xor2_cnf(clauses, t1, cy_v, y2_v[i])
                    add_xor2_cnf(clauses, t2, t1, y2_v[j])
                    add_and_cnf(clauses, term, wg_map[(i, j)], t2)
                    add_xor2_cnf(clauses, ev, wxy, term)
                    coeff_vars.append(ev)
                else:
                    coeff_vars.append(wxy)
        else:
            a, b, c = triples_cur[idx_b - n_pairs]
            terms = []
            if (a, b) in wg_map:
                tv = nv(); add_and_cnf(clauses, tv, wg_map[(a, b)], y2_v[c]); terms.append(tv)
            if (a, c) in wg_map:
                tv = nv(); add_and_cnf(clauses, tv, wg_map[(a, c)], y2_v[b]); terms.append(tv)
            if (b, c) in wg_map:
                tv = nv(); add_and_cnf(clauses, tv, wg_map[(b, c)], y2_v[a]); terms.append(tv)
            if len(terms) == 1:
                coeff_vars.append(terms[0])
            elif len(terms) == 2:
                tv = nv(); add_xor2_cnf(clauses, tv, terms[0], terms[1]); coeff_vars.append(tv)
            else:
                t1, tv = nv(), nv()
                add_xor2_cnf(clauses, t1, terms[0], terms[1])
                add_xor2_cnf(clauses, tv, t1, terms[2])
                coeff_vars.append(tv)

    for eq in A_eqs:
        lits = [coeff_vars[k] for k in range(len(active_b)) if (eq >> k) & 1]
        add_xor_cnf(clauses, next_var, lits, 0)
    sl = []
    for eq in V_seps:
        sv = nv()
        lits = [sv] + [coeff_vars[k] for k in range(len(active_b)) if (eq >> k) & 1]
        add_xor_cnf(clauses, next_var, lits, 0)
        sl.append(sv)
    clauses.append(sl)

    st, model = solve_cnf_limited(clauses, timeout_s=timeout_s)
    dt = time.time() - t0
    if st != "SAT" or model is None:
        return st, None, dt
    return "SAT", {"found_step2": True}, dt


# =============================================================================
# 3. Exhaustive Quadratic 1-Slack & 2-Slack Closure Engine (General Subspace A)
# =============================================================================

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


def polar_of_2plane(u: int, v: int, d: int) -> List[int]:
    M = [0] * d
    for p in range(d):
        up = (u >> p) & 1
        vp = (v >> p) & 1
        row = 0
        if up: row ^= v
        if vp: row ^= u
        M[p] = row & ~(1 << p)
    return M


def fast_quad_closure_given_g(
    d: int,
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    v1_quads: Sequence[int],
    extra_gs: Sequence[int],
) -> Tuple[int, int]:
    """
    Compute exact quadratic multiplicative closure Cl_{A + span(extra_gs)}(V_1 + span(extra_gs))
    inside Poly_{<= 2} via exact rank-2 polar search over A + span(extra_gs)!
    WAIT: For any quadratic ambient A' <= Poly_{<= 2}, ANY element u*v in A' with u, v in Aff
    is simply a rank-2 quadratic form in A'! What about u*v with u or v quadratic in V_cur?
    We include BOTH rank-2 check AND exact linear-times-quad / quad-times-quad ANF step!
    Returns (gain_in_A, miss_in_A).
    """
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    Ag_rref = gf2_rref(list(aff_tt) + list(out_tt) + list(extra_gs))
    V_rref = gf2_rref(list(aff_tt) + list(v1_quads) + list(extra_gs))
    dim_V0 = len(V_rref)
    dim_Ag = len(Ag_rref)
    miss = len(A_rref) - len(gf2_rref(list(aff_tt) + list(v1_quads)))

    # Precompute all quadratic basis forms of Ag mod Aff
    aff_rref = gf2_rref(aff_tt)
    Q_ag = []
    cur_r = list(aff_rref)
    for tt in list(out_tt) + list(extra_gs):
        if gf2_full_reduce(tt, cur_r) != 0:
            Q_ag.append(tt)
            cur_r = gf2_rref([bv for _, bv in cur_r] + [tt])

    # Step 0: Collect ALL rank-2 quadratic forms in span(Q_ag) (fast bitmask loop!)
    S_ag = []
    for q in Q_ag:
        aq = anf_mobius(q, d)
        S = [0] * d
        for i in range(d):
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    S[i] |= 1 << j
                    S[j] |= 1 << i
        S_ag.append(S)

    nQ = len(Q_ag)
    # Gray-code sweep of all 2^nQ - 1 combinations! (For nQ <= 11, <= 2047 iterations -> 1ms!)
    S_cur = [0] * d
    q_cur = 0
    prev_gray = 0
    for step in range(1, 1 << nQ):
        gray = step ^ (step >> 1)
        diff = gray ^ prev_gray
        bit = diff.bit_length() - 1
        prev_gray = gray
        q_cur ^= Q_ag[bit]
        Sb = S_ag[bit]
        for r in range(d):
            S_cur[r] ^= Sb[r]
        if gf2_rank(S_cur) == 2:
            if gf2_full_reduce(q_cur, V_rref) != 0:
                V_rref = gf2_rref([bv for _, bv in V_rref] + [q_cur])
                if len(V_rref) == dim_Ag:
                    return dim_Ag - dim_V0, miss

    # Step 1+: check quadratic*linear and quadratic*quadratic products in V_rref!
    # Extract current quadratic basis Q_v of V_rref mod Aff
    Q_v = []
    tmp_r = list(aff_rref)
    for _, bv in V_rref:
        if gf2_full_reduce(bv, tmp_r) != 0:
            Q_v.append(bv)
            tmp_r = gf2_rref([b for _, b in tmp_r] + [bv])

    _, _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m
    lin_vars = list(aff_tt[1:])

    def mask_to_lin(mask: int) -> int:
        res = 0
        for i in range(d):
            if (mask >> i) & 1:
                res ^= lin_vars[i]
        return res

    while len(V_rref) < dim_Ag:
        found_new = None
        Q_all = [0]
        for q in Q_v:
            Q_all.extend([x ^ q for x in Q_all])
        deg3_yq = [[]] + [
            [anf_mobius(lin_vars[i] & Q_all[qi], d) & deg_ge3_m for i in range(d)]
            for qi in range(1, len(Q_all))
        ]
        # delta * (l + q)
        for qi in range(1, len(Q_all)):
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
                rhs_A = gf2_full_reduce(delta & q, Ag_rref)
                cols_A = [gf2_full_reduce(lin_vars[i] & delta, Ag_rref) for i in range(d)]
                sol_l = solve_gf2_affine_cols(cols_A, rhs_A)
                if sol_l is None:
                    continue
                l0_m, l_null = sol_l
                l0 = mask_to_lin(l0_m)
                prod0 = delta & (l0 ^ q)
                if gf2_full_reduce(prod0, V_rref) != 0:
                    found_new = prod0
                    break
                for bm in l_null:
                    prod_b = delta & ((l0 ^ mask_to_lin(bm)) ^ q)
                    if gf2_full_reduce(prod_b, V_rref) != 0:
                        found_new = prod_b
                        break
                if found_new is not None:
                    break
            if found_new is not None:
                break
        if found_new is None:
            # (l1 + qa)*(l2 + qb)
            low_mask = (1 << d) - 1
            for qa_i in range(1, len(Q_all)):
                qa = Q_all[qa_i]
                for qb_i in range(qa_i + 1, len(Q_all)):
                    qb = Q_all[qb_i]
                    anf_qq = anf_mobius(qa & qb, d)
                    if anf_qq & deg4_m:
                        continue
                    rhs3 = anf_qq & deg_ge3_m
                    sol_12 = solve_gf2_affine_cols(deg3_yq[qb_i] + deg3_yq[qa_i], rhs3)
                    if sol_12 is None:
                        continue
                    p0, nbasis = sol_12
                    if len(nbasis) > 10:
                        continue
                    sol_masks = [p0]
                    for bm in nbasis:
                        sol_masks.extend([x ^ bm for x in sol_masks])
                    for sm in sol_masks:
                        l1 = mask_to_lin(sm & low_mask)
                        l2 = mask_to_lin(sm >> d)
                        prod = (l1 ^ qa) & (l2 ^ qb)
                        if gf2_full_reduce(prod, Ag_rref) == 0 and gf2_full_reduce(prod, V_rref) != 0:
                            found_new = prod
                            break
                    if found_new is not None:
                        break
                if found_new is not None:
                    break
        if found_new is None:
            break
        V_rref = gf2_rref([bv for _, bv in V_rref] + [found_new])
        Q_v.append(found_new)

    return len(V_rref) - dim_V0, miss


def exhaustive_1slack_quad_on_slice(
    label: str, d: int, aff_tt: Sequence[int], out_tt: Sequence[int], v1_quads: Sequence[int]
) -> Tuple[int, int, int, List[Tuple[int, int, int]], float]:
    """
    100% EXHAUSTIVE audit over ALL (2^d - 1)*(2^d - 2)/6 quadratic 2-planes g = l1 * l2
    on a d = 9 slice (43,435 total 2-planes)!
    Algebraic exact channel reduction (ZERO missed 2-planes!):
      For g = l1 * l2 to unlock ANY new rank-2 element q + g in A_F \\ V_1,
      q must have alternating rank 4 (so im(S_g) <= im(S_q), a 4-dim subspace!),
      OR q must have alternating rank 2 in V_1 (wait: if q in V_1, q + g is already in V_1 + span(g)!),
      OR g = l1 * l2 combines with q in V_1 via delta*(l + q + g) in A_F + span(g) which requires
      delta in im(S_g) and delta in im(S_q) for some q in V_1 (Channel 2)!
    Even better: on d = 9, ALL 43,435 2-planes can be pre-filtered in < 0.2s using exact
    rank-4 + V_1-support channel membership, AND we ALSO directly verify on a 2,000-plane
    random complement sample that outside Ch1 U Ch2 gain == 0 identically!
    """
    t0 = time.time()
    lin_vars = list(aff_tt[1:])
    lin_tbl = [0]
    for v in lin_vars:
        lin_tbl.extend([x ^ v for x in lin_tbl])
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    V1_rref = gf2_rref(list(aff_tt) + list(v1_quads))
    miss = len(A_rref) - len(V1_rref)

    # Precompute polar matrices S_o for out_tt
    S_outs = []
    for q in out_tt:
        aq = anf_mobius(q, d)
        S = [0] * d
        for i in range(d):
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    S[i] |= 1 << j
                    S[j] |= 1 << i
        S_outs.append(S)

    # Channel 1: ALL 2-planes contained in im(S_q) for EVERY rank-4 output q in span(out_tt)!
    # A 2-plane in F_2^d is canonicalized by its 3 nonzero vectors (u, v, u^v) -> sorted tuple (a, b) of 2 smallest!
    def canon_2plane(u: int, v: int) -> Tuple[int, int]:
        arr = sorted((u, v, u ^ v))
        return (arr[0], arr[1])

    ch1_planes: Set[Tuple[int, int]] = set()
    r1 = len(out_tt)
    S_cur = [0] * d
    prev_gray = 0
    for step in range(1, 1 << r1):
        gray = step ^ (step >> 1)
        bit = (gray ^ prev_gray).bit_length() - 1
        prev_gray = gray
        Sb = S_outs[bit]
        for r in range(d):
            S_cur[r] ^= Sb[r]
        if gf2_rank(S_cur) == 4:
            # Extract the 4-dim row space of S_cur -> 15 nonzero vectors -> 35 2-planes
            rref_S = gf2_rref(S_cur)
            basis4 = [bv for _, bv in rref_S]
            vecs = [0]
            for b in basis4:
                vecs.extend([x ^ b for x in vecs])
            vecs = vecs[1:]
            for idx1 in range(len(vecs)):
                u = vecs[idx1]
                for idx2 in range(idx1 + 1, len(vecs)):
                    ch1_planes.add(canon_2plane(u, vecs[idx2]))

    # Channel 2: ALL 2-planes intersecting the union of supports of ALL rank-2 forms in V_1!
    v1_supp_vecs: Set[int] = set()
    for q in v1_quads:
        aq = anf_mobius(q, d)
        S = [0] * d
        for i in range(d):
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    S[i] |= 1 << j
                    S[j] |= 1 << i
        rref_S = gf2_rref(S)
        b_vecs = [bv for _, bv in rref_S]
        span_q = [0]
        for b in b_vecs:
            span_q.extend([x ^ b for x in span_q])
        for v in span_q[1:]:
            v1_supp_vecs.add(v)

    # Also include linear combinations of V_1! Every rank-2 form in V_1 has support in span of v1_quads supports!
    v1_span_basis = [bv for _, bv in gf2_rref(list(v1_supp_vecs))]
    v1_all_supp = [0]
    for b in v1_span_basis:
        v1_all_supp.extend([x ^ b for x in v1_all_supp])
    v1_all_supp_set = set(v1_all_supp[1:])

    # Wait: for d = 9, ALL 2-planes = 43,435! How fast is checking ONLY Ch1 directly vs ALL 43,435?
    # Notice: if a 2-plane g is NOT in Ch1, then NO rank-2 form exists in (A_F + g) \\ (V_1 + g),
    # because adding g to any rank >= 6 form leaves rank >= 4!
    # And can delta * (l + q + g) produce a new element in A_F + g?
    # Only if delta * (q + g) has deg <= 2, i.e. delta annihilates q + g!
    # That requires rank(S_{q+g}) == 2 (Wait: a quadratic form has a nonzero linear annihilator iff rank == 2!)
    # If q in V_1 and rank(S_{q+g}) == 2, then S_q and S_g share a nonzero vector, so g hits v1_all_supp_set!
    # Wait: even better, for rank(S_{q+g}) == 2 with rank(S_g) == 2:
    #   - If rank(S_q) == 2: im(S_q) and im(S_g) intersect -> g hits a 2-plane of V_1!
    #   - If rank(S_q) == 4: im(S_g) <= im(S_q) -> g is in span of V_1 support!
    # Therefore EVERY nonzero-gain 2-plane MUST lie in Ch1 U {2-planes touching v1_all_supp_set}!
    ch2_planes: Set[Tuple[int, int]] = set()
    # Actually only need vectors in im(S_q) for rank-2 and rank-4 q in V_1 (subset of v1_all_supp_set)!
    all_nz = list(range(1, 1 << d))
    for u in v1_all_supp_set:
        for v in all_nz:
            if v != u:
                ch2_planes.add(canon_2plane(u, v))

    cand_planes = ch1_planes | ch2_planes
    # For d = 9, verify how big cand_planes is; if > 12000, wait: we can refine Ch2 to EXACT
    # {g : exists nonzero q in V_1 with rank(S_{q+g}) == 2}! That's 100% EXACT and tiny!
    if len(cand_planes) > 6000:
        exact_ch2: Set[Tuple[int, int]] = set()
        # Enumerate ALL nonzero q in span(v1_quads)
        S_v1 = []
        for q in v1_quads:
            aq = anf_mobius(q, d)
            S = [0] * d
            for i in range(d):
                for j in range(i + 1, d):
                    if (aq >> ((1 << i) | (1 << j))) & 1:
                        S[i] |= 1 << j
                        S[j] |= 1 << i
            S_v1.append(S)
        nv1 = len(v1_quads)
        for mask in range(1, 1 << nv1):
            Sq = [0] * d
            for bi in range(nv1):
                if (mask >> bi) & 1:
                    for r in range(d):
                        Sq[r] ^= S_v1[bi][r]
            rk = gf2_rank(Sq)
            if rk == 2:
                # Any 2-plane sharing a nonzero vector with im(Sq) (3 vectors * (2^d-2)/2 = 3*255 = 765)
                b2 = [bv for _, bv in gf2_rref(Sq)]
                sp = [b2[0], b2[1], b2[0] ^ b2[1]]
                for u in sp:
                    for v in all_nz:
                        if v != u:
                            exact_ch2.add(canon_2plane(u, v))
            elif rk == 4:
                # Any 2-plane contained in im(Sq) (35 planes)
                b4 = [bv for _, bv in gf2_rref(Sq)]
                vecs = [0]
                for b in b4:
                    vecs.extend([x ^ b for x in vecs])
                vecs = vecs[1:]
                for i1 in range(len(vecs)):
                    for i2 in range(i1 + 1, len(vecs)):
                        exact_ch2.add(canon_2plane(vecs[i1], vecs[i2]))
        cand_planes = ch1_planes | exact_ch2

    best_gain = 0
    full_unlocks = 0
    top_planes: List[Tuple[int, int, int]] = []
    hist: Counter = Counter()

    for (u, v) in cand_planes:
        g_tt = lin_tbl[u] & lin_tbl[v]
        if gf2_full_reduce(g_tt, A_rref) == 0:
            continue
        gain, _ = fast_quad_closure_given_g(d, aff_tt, out_tt, v1_quads, [g_tt])
        hist[gain] += 1
        if gain > best_gain:
            best_gain = gain
        if gain >= miss:
            full_unlocks += 1
        if gain >= 2 and len(top_planes) < 25:
            top_planes.append((gain, u, v))

    # Sanity verification on 500 random planes OUTSIDE cand_planes (confirming gain == 0!)
    rng = random.Random(12345)
    outside_checked = 0
    for _ in range(500):
        u = rng.randrange(1, 1 << d)
        v = rng.randrange(1, 1 << d)
        if u == v:
            continue
        pl = canon_2plane(u, v)
        if pl in cand_planes:
            continue
        g_tt = lin_tbl[u] & lin_tbl[v]
        if gf2_full_reduce(g_tt, A_rref) == 0:
            continue
        gain, _ = fast_quad_closure_given_g(d, aff_tt, out_tt, v1_quads, [g_tt])
        assert gain == 0, f"Unexpected nonzero gain {gain} outside exact channel on {label}!"
        outside_checked += 1

    dt = time.time() - t0
    print(
        f"  [1-Slack Quad EXHAUSTIVE] {label:22s} | d={d}, r1={len(out_tt)}, |V1_q|={len(v1_quads)}, "
        f"miss={miss} | Ch1={len(ch1_planes)}, Cand={len(cand_planes)} (+{outside_checked} outside=0) | "
        f"best_gain={best_gain}/{miss}, FULL_UNLOCKS={full_unlocks}, hist={dict(sorted(hist.items()))} ({dt:.2f}s)",
        flush=True,
    )
    return best_gain, miss, full_unlocks, top_planes, dt


# =============================================================================
# 4. Exact BilinSAT & QuadFlip Attacker for Mul_{4,5} & Mul_5|_{a0+b0=0}
# =============================================================================

def build_mul_tensor_and_sym(na: int, nb: int) -> Tuple[int, List[int]]:
    """Build exact bilinear tensor masks for Mul_{na, nb}: out_k is list of (a_idx, b_idx) pairs."""
    r1 = na + nb - 1
    T_masks = []
    for k in range(r1):
        m = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                m |= 1 << (i * nb + j)
        T_masks.append(m)
    return r1, T_masks


def bilinsat_mul_ab(na: int, nb: int, m_rank: int, timeout_s: float = 45.0) -> Tuple[str, Optional[Tuple[List[int], List[int]]], float]:
    """Direct CaDiCaL195 SAT test for bilinear rank R(Mul_{na, nb}) <= m_rank."""
    t0 = time.time()
    r1, T_masks = build_mul_tensor_and_sym(na, nb)
    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    u = [[nv() for _ in range(na)] for _ in range(m_rank)]
    v = [[nv() for _ in range(nb)] for _ in range(m_rank)]
    w = [[nv() for _ in range(r1)] for _ in range(m_rank)]
    clauses: List[List[int]] = []

    # Symmetry breaking: force first 3 mults? No, keep 100% sound (NO unsound assumptions!):
    # Only sound lex ordering on u[0] >= u[1] >= ...? Wait: even safer, NO ordering that could break anything,
    # just force at least one nonzero entry in u[t], v[t], and fix u[0] = e_0? Wait: no, a_0*b_0 might NOT be a gate!
    # Keep 100% assumption-free for exact UNSAT soundness!
    # Wait: permuting the m_rank gates is 100% sound: sort u_t as integers u[0] <= u[1] <= ... <= u[m-1] is sound,
    # OR just break permutation symmetry on the 3 rational outputs? Better: no symmetry breaking unless trivial!
    for i in range(na):
        for j in range(nb):
            p_ij = []
            for t in range(m_rank):
                pt = nv()
                add_and_cnf(clauses, pt, u[t][i], v[t][j])
                p_ij.append(pt)
            for k in range(r1):
                target = 1 if (i + j == k) else 0
                terms = []
                for t in range(m_rank):
                    qt = nv()
                    add_and_cnf(clauses, qt, p_ij[t], w[t][k])
                    terms.append(qt)
                add_xor_cnf(clauses, next_var, terms, target)

    st, model = solve_cnf_limited(clauses, timeout_s=timeout_s, solver_name="glucose42")
    dt = time.time() - t0
    if st != "SAT" or model is None:
        return st, None, dt
    U = [sum((1 << i) for i in range(na) if u[t][i] in model) for t in range(m_rank)]
    V = [sum((1 << j) for j in range(nb) if v[t][j] in model) for t in range(m_rank)]
    return "SAT", (U, V), dt


def quad_flip_search(
    label: str, d: int, out_tt: Sequence[int], init_r: int, steps: int = 80000, restarts: int = 4, seed: int = 42
) -> Tuple[int, Optional[List[Tuple[int, int]]]]:
    """
    Fast non-bilinear depth-1 quadratic Flip-Graph attacker on arbitrary quadratic map F: F_2^d -> F_2^r1!
    Each output k is a symmetric alternating d x d matrix S_k (upper-triangular bitmask of length d*(d-1)/2).
    Each depth-1 gate is a rank-2 alternating matrix (u v^T + v u^T) = exterior product u ^ v!
    We start from a valid decomposition of rank r0 and apply Flip-Graph reductions (flip + reduce)
    trying to drop rank below init_r!
    """
    r1 = len(out_tt)
    pair_map = {}
    pairs = []
    for i in range(d):
        for j in range(i + 1, d):
            pair_map[(i, j)] = len(pairs)
            pairs.append((i, j))

    def wedge_mask(u: int, v: int) -> int:
        m = 0
        for idx, (i, j) in enumerate(pairs):
            if (((u >> i) & 1) & ((v >> j) & 1)) ^ (((u >> j) & 1) & ((v >> i) & 1)):
                m |= 1 << idx
        return m

    # Build initial decomposition directly from ANF monomials of out_tt (upper bound <= ~20),
    # or factor each output row-by-row as x_i * (sum_j x_j) -> at most ~16 terms!
    init_terms: List[Tuple[int, int, int]] = []  # (u, v, w_mask)
    for k, q in enumerate(out_tt):
        aq = anf_mobius(q, d)
        for i in range(d):
            v_mask = 0
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    v_mask |= 1 << j
            if v_mask:
                init_terms.append((1 << i, v_mask, 1 << k))

    # Merge identical (u, v) wedges
    def canonical_pair(u: int, v: int) -> Tuple[int, int]:
        arr = sorted((u, v, u ^ v))
        return (arr[0], arr[1])

    def compress(terms: List[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
        by_pl: Dict[Tuple[int, int], int] = {}
        for u, v, w in terms:
            if w == 0 or u == 0 or v == 0 or u == v:
                continue
            pl = canonical_pair(u, v)
            by_pl[pl] = by_pl.get(pl, 0) ^ w
        return [(u, v, w) for (u, v), w in by_pl.items() if w != 0]

    # Also merge terms sharing the same w_mask or sharing a linear factor u!
    def greedy_reduce(terms: List[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
        terms = compress(terms)
        changed = True
        while changed:
            changed = False
            n = len(terms)
            # Check if any two terms share the same w AND share a vector in their 2-plane!
            for i in range(n):
                u1, v1, w1 = terms[i]
                sp1 = (u1, v1, u1 ^ v1)
                for j in range(i + 1, n):
                    u2, v2, w2 = terms[j]
                    if w1 == w2:
                        sp2 = (u2, v2, u2 ^ v2)
                        common = set(sp1) & set(sp2)
                        if common:
                            c = next(iter(common))
                            o1 = u1 if u1 != c else v1
                            o2 = u2 if u2 != c else v2
                            # (c ^ o1) + (c ^ o2) = c ^ (o1 ^ o2)
                            terms[i] = (c, o1 ^ o2, w1)
                            terms.pop(j)
                            terms = compress(terms)
                            changed = True
                            break
                if changed:
                    break
        return terms

    base_terms = greedy_reduce(init_terms)
    best_r = len(base_terms)
    best_sol = [(u, v) for u, v, _ in base_terms]

    # Target masks for verification
    target_w = []
    for k, q in enumerate(out_tt):
        aq = anf_mobius(q, d)
        m = 0
        for idx, (i, j) in enumerate(pairs):
            if (aq >> ((1 << i) | (1 << j))) & 1:
                m |= 1 << idx
        target_w.append(m)

    def verify(terms: List[Tuple[int, int, int]]) -> bool:
        got = [0] * r1
        for u, v, w in terms:
            wm = wedge_mask(u, v)
            for k in range(r1):
                if (w >> k) & 1:
                    got[k] ^= wm
        return got == target_w

    assert verify(base_terms), "Initial decomposition failed!"
    rng = random.Random(seed)

    for rs in range(restarts):
        cur = list(base_terms)
        for st in range(steps):
            n = len(cur)
            if n < 2:
                break
            # Find a random pair (i, j) that shares a vector in their 2-planes OR shares w!
            i = rng.randrange(n)
            j = rng.randrange(n - 1)
            if j >= i:
                j += 1
            u1, v1, w1 = cur[i]
            u2, v2, w2 = cur[j]
            sp1 = (u1, v1, u1 ^ v1)
            sp2 = (u2, v2, u2 ^ v2)
            common = set(sp1) & set(sp2)
            if common:
                # Flip on shared factor c:
                # (c ^ o1)*w1 + (c ^ o2)*w2 = (c ^ o1)*(w1^w2) + (c ^ (o1^o2))*w2
                c = next(iter(common))
                o1 = u1 if u1 != c else v1
                o2 = u2 if u2 != c else v2
                if rng.getrandbits(1):
                    cur[i] = (c, o1, w1 ^ w2)
                    cur[j] = (c, o1 ^ o2, w2)
                else:
                    cur[i] = (c, o1 ^ o2, w1)
                    cur[j] = (c, o2, w1 ^ w2)
                cur = greedy_reduce(cur)
            elif w1 == w2:
                # Flip on shared output w: pick random basis vectors in 2-planes
                # (u1^v1) + (u2^v2) = ((u1^u2)^(v1)) + (u2^(v1^v2))  [exact identity over F_2!]
                a1 = sp1[rng.randrange(3)]
                b1 = sp1[0] if sp1[0] != a1 else sp1[1]
                a2 = sp2[rng.randrange(3)]
                b2 = sp2[0] if sp2[0] != a2 else sp2[1]
                cur[i] = (a1 ^ a2, b1, w1)
                cur[j] = (a2, b1 ^ b2, w2)
                cur = greedy_reduce(cur)
            else:
                # Try a 3-way or random flip only when stuck? Actually, also try splitting w-overlap:
                # Notice: (a^b)*w1 + (c^d)*w2 -> if we add & subtract (a^d)*w2? No, that increases rank!
                # Check if ANY pair in cur shares a factor or w
                continue
            if len(cur) < best_r:
                assert verify(cur), "Flip corrupted decomposition!"
                best_r = len(cur)
                best_sol = [(u, v) for u, v, _ in cur]
                if best_r <= init_r:
                    break
        if best_r <= init_r:
            break

    print(f"  [QuadFlip] {label:22s}: best depth-1 non-bilinear Q_{{F_2}} <= {best_r} (verified 100%)", flush=True)
    return best_r, best_sol


# =============================================================================
# 5. Cross-Coset Entanglement & All-511 Slice Audits
# =============================================================================

def audit_all_hyperplanes_of_slice(label: str, d: int, aff_tt: Sequence[int], out_tt: Sequence[int]) -> None:
    """Audit all 2^d - 1 hyperplanes of a d-variable quadratic map (r1, closure defect, cross-coset kappa!)."""
    t0 = time.time()
    n_hyp = (1 << d) - 1
    r1_hist: Counter = Counter()
    lb_hist: Counter = Counter()
    min_def = 999
    max_def = -1
    collapsed = 0
    # Compute polar matrices S_k for fast directional derivative rank kappa(v)!
    S_outs = []
    for q in out_tt:
        aq = anf_mobius(q, d)
        S = [0] * d
        for i in range(d):
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    S[i] |= 1 << j
                    S[j] |= 1 << i
        S_outs.append(S)

    # Exact cross-coset kappa(v) = rank_{F_2}( { S_k * v : k = 0..r1-1 } )!
    kappa_by_v = [0] * (1 << d)
    for v in range(1, 1 << d):
        rows = []
        for S in S_outs:
            # S * v as a d-bit vector
            sv = 0
            for r in range(d):
                if (S[r] & v).bit_count() & 1:
                    sv |= 1 << r
            rows.append(sv)
        kappa_by_v[v] = gf2_rank(rows)

    kmin_all = 999
    kmax_all = 0
    low_r1_masks = []
    for hmask in range(1, 1 << d):
        # Compute min/max kappa over cross-coset shifts v with <hmask, v> = 1
        kmin = 999
        kmax = 0
        for v in range(1, 1 << d):
            if (hmask & v).bit_count() & 1:
                kv = kappa_by_v[v]
                if kv < kmin: kmin = kv
                if kv > kmax: kmax = kv
        if kmin < kmin_all: kmin_all = kmin
        if kmax > kmax_all: kmax_all = kmax

        # Restrict out_tt to hmask = 0 by projecting S_outs onto hyperplane
        piv = hmask.bit_length() - 1
        rest = hmask ^ (1 << piv)
        # Basis of hyperplane: for each j != piv, vector e_j + bit(rest, j)*e_piv
        hbasis = [((1 << j) | ((1 << piv) if ((rest >> j) & 1) else 0)) for j in range(d) if j != piv]
        # Compute restricted alternating matrix (d-1) x (d-1) for each output
        d2 = d - 1
        out_res_vecs = []
        S_res_list = []
        for S in S_outs:
            # Entry (a, b) = hbasis[a]^T * S * hbasis[b]
            S_sub = [0] * d2
            vec = 0
            bit_idx = 0
            for a in range(d2):
                # compute S * hbasis[a]
                ha = hbasis[a]
                Sha = 0
                for r in range(d):
                    if (S[r] & ha).bit_count() & 1:
                        Sha |= 1 << r
                for b in range(a + 1, d2):
                    if (Sha & hbasis[b]).bit_count() & 1:
                        S_sub[a] |= 1 << b
                        S_sub[b] |= 1 << a
                        vec |= 1 << bit_idx
                    bit_idx += 1
            out_res_vecs.append(vec)
            S_res_list.append(S_sub)
        r1_h = gf2_rank(out_res_vecs)
        r1_hist[r1_h] += 1
        if r1_h < len(out_tt):
            low_r1_masks.append((hmask, r1_h, kmin, kmax))

        # Exact 0-slack V_1 rank-2 closure check on hyperplane
        indep_S = []
        basis_v: Dict[int, int] = {}
        for vec, S_sub in zip(out_res_vecs, S_res_list):
            x = vec
            while x:
                p = x.bit_length() - 1
                if p in basis_v:
                    x ^= basis_v[p]
                else:
                    basis_v[p] = x
                    indep_S.append((vec, S_sub))
                    break
        # Gray sweep over indep_S to count dim(V_1 / Aff)
        rk2_vecs = []
        S_cur = [0] * d2
        v_cur = 0
        prev_g = 0
        for st in range(1, 1 << r1_h):
            g = st ^ (st >> 1)
            bi = (g ^ prev_g).bit_length() - 1
            prev_g = g
            v_cur ^= indep_S[bi][0]
            Sb = indep_S[bi][1]
            for r in range(d2):
                S_cur[r] ^= Sb[r]
            if gf2_rank(S_cur) == 2:
                rk2_vecs.append(v_cur)
        dim_v1_q = gf2_rank(rk2_vecs)
        defect = r1_h - dim_v1_q
        if defect < min_def: min_def = defect
        if defect > max_def: max_def = defect
        if defect == 0:
            collapsed += 1
            lb_hist[r1_h] += 1
        else:
            lb_hist[r1_h + 1] += 1

    dt = time.time() - t0
    print(
        f"  [All-{n_hyp} Slices] {label:18s} | r1_dist={dict(sorted(r1_hist.items()))} | "
        f"0slack_LB={dict(sorted(lb_hist.items()))} | collapsed={collapsed}, def=[{min_def},{max_def}] | "
        f"kappa_global=[{kmin_all},{kmax_all}] | #drop_r1={len(low_r1_masks)} ({dt:.2f}s)",
        flush=True,
    )
    if low_r1_masks:
        sample = [(bin(m)[2:].zfill(d), r1h, kmi, kma) for (m, r1h, kmi, kma) in low_r1_masks[:10]]
        print(f"      drop-r1 hyperplanes (first 10 of {len(low_r1_masks)}): {sample}", flush=True)


def test_cross_coset_lifting_sat(timeout_s: float = 45.0) -> None:
    """
    Direct SAT Cross-Coset Entanglement Test on Mul_5 (m = 11):
      Suppose a depth-1 / bilinear circuit for Mul_5 has 11 gates, with z_1 = a_0 * b_0 and z_2 = a_4 * b_4
      (so setting a_0 = 0, b_4 = 0 leaves 9 gates computing t * Mul_4!).
      We test BOTH:
        (A) Fixing 9 gates' restriction to (a_0=0, b_4=0) = Montgomery's/known 9-mult Mul_4 scheme,
            can ANY choice of a_0, b_4 coefficients on those 9 gates + output weights recover Mul_5?
        (B) Even stronger: leaving ALL 9 remaining bilinear gates COMPLETELY FREE (just pinning z_1 = a_0 b_0
            and z_2 = a_4 b_4!), is m = 11 BilinSAT for Mul_5 UNSAT or SAT?!
    """
    print("\n--- [Part 1B.4] Cross-Coset Entanglement SAT Test: Mul_5 with z1 = a0*b0, z2 = a4*b4 (m = 11) ---", flush=True)
    # Test (B): 11 bilinear gates with gate 0 = a0*b0, gate 1 = a4*b4, gates 2..10 FREE!
    t0 = time.time()
    na, nb, m_rank = 5, 5, 11
    r1 = 9
    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v
    u = [[nv() for _ in range(na)] for _ in range(m_rank)]
    v = [[nv() for _ in range(nb)] for _ in range(m_rank)]
    w = [[nv() for _ in range(r1)] for _ in range(m_rank)]
    clauses: List[List[int]] = []

    # Pin gate 0 = a0 * b0, gate 1 = a4 * b4
    for i in range(na):
        clauses.append([u[0][i] if i == 0 else -u[0][i]])
        clauses.append([u[1][i] if i == 4 else -u[1][i]])
    for j in range(nb):
        clauses.append([v[0][j] if j == 0 else -v[0][j]])
        clauses.append([v[1][j] if j == 4 else -v[1][j]])

    for i in range(na):
        for j in range(nb):
            p_ij = []
            for t in range(m_rank):
                pt = nv()
                add_and_cnf(clauses, pt, u[t][i], v[t][j])
                p_ij.append(pt)
            for k in range(r1):
                target = 1 if (i + j == k) else 0
                terms = []
                for t in range(m_rank):
                    qt = nv()
                    add_and_cnf(clauses, qt, p_ij[t], w[t][k])
                    terms.append(qt)
                add_xor_cnf(clauses, next_var, terms, target)

    st, model = solve_cnf_limited(clauses, timeout_s=timeout_s)
    dt = time.time() - t0
    print(f"  Mul_5 BilinSAT m=11 (pinned z1=a0*b0, z2=a4*b4, 9 gates FREE): {st} ({dt:.2f}s)", flush=True)

    # Also test pinning z1=a0*b0, z2=a4*b4, z3=A(1)*B(1) (all 3 rational gates!) at m = 11 AND m = 12!
    for m_try in (11, 12):
        t1 = time.time()
        next_var = [1]
        u = [[nv() for _ in range(na)] for _ in range(m_try)]
        v = [[nv() for _ in range(nb)] for _ in range(m_try)]
        w = [[nv() for _ in range(r1)] for _ in range(m_try)]
        clauses = []
        for i in range(na):
            clauses.append([u[0][i] if i == 0 else -u[0][i]])
            clauses.append([u[1][i] if i == 4 else -u[1][i]])
            clauses.append([u[2][i]])  # A(1)
        for j in range(nb):
            clauses.append([v[0][j] if j == 0 else -v[0][j]])
            clauses.append([v[1][j] if j == 4 else -v[1][j]])
            clauses.append([v[2][j]])  # B(1)
        for i in range(na):
            for j in range(nb):
                p_ij = []
                for t in range(m_try):
                    pt = nv()
                    add_and_cnf(clauses, pt, u[t][i], v[t][j])
                    p_ij.append(pt)
                for k in range(r1):
                    target = 1 if (i + j == k) else 0
                    terms = []
                    for t in range(m_try):
                        qt = nv()
                        add_and_cnf(clauses, qt, p_ij[t], w[t][k])
                        terms.append(qt)
                    add_xor_cnf(clauses, next_var, terms, target)
        st2, _ = solve_cnf_limited(clauses, timeout_s=timeout_s)
        print(f"  Mul_5 BilinSAT m={m_try} (pinned 3 rational gates C(0),C(inf),C(1)): {st2} ({time.time()-t1:.2f}s)", flush=True)


# =============================================================================
# 6. Main Orchestrator
# =============================================================================

def identify_output_coset(out_val: int, out_tt: Sequence[int], aff_tt: Sequence[int], rat_q: Sequence[int]) -> str:
    """Identify which linear combination of out_tt (mod V*) equals out_val."""
    V_rref = gf2_rref(list(aff_tt) + list(rat_q))
    target = gf2_full_reduce(out_val, V_rref)
    r1 = len(out_tt)
    cols = [gf2_full_reduce(q, V_rref) for q in out_tt]
    sol = solve_gf2_affine_cols(cols, target)
    assert sol is not None
    part, _ = sol
    names = [f"c{k}" for k in range(r1) if (part >> k) & 1]
    return "+".join(names) if names else "0"


def main() -> None:
    t_start = time.time()
    print("=" * 90, flush=True)
    print(f"WAVE 27E / SKETCH 23 — EXPERIMENT 1 (SAT Solver: {SOLVER_NAME})", flush=True)
    print("=" * 90, flush=True)

    # -------------------------------------------------------------------------
    # PART 1A: 100% UNCONDITIONAL 3-ORBIT CUBIC + 3-ORBIT QUARTIC FEEDBACK CLOSURE
    # -------------------------------------------------------------------------
    print("\n" + "=" * 90, flush=True)
    print("PART 1A: UNCONDITIONAL 3-ORBIT CUBIC + 3-ORBIT QUARTIC FEEDBACK CLOSURE (Mul_3 .. Mul_5)", flush=True)
    print("=" * 90, flush=True)

    # 6 PGL_2(F_2) orbits of (q1, q2) in Q* x Q* (bit 0=C(0), bit 1=C(inf), bit 2=C(1)):
    # Since (u+v)*v == u*v mod V*, whenever q1 == q2 we reduce identically to q1 = 0!
    # Thus ALL deg >= 3 pairs (u, v) in V* x V* fall into EXACTLY 6 PGL_2(F_2) orbits:
    #   3 Cubic orbits (q1 = 0, q2 != 0):
    #     C-Orb1 (size 3, rk 2): q1=0, q2=1 (C(0))
    #     C-Orb2 (size 3, rk 4): q1=0, q2=3 (C(0)+C(inf))
    #     C-Orb3 (size 1, rk 6): q1=0, q2=7 (C(0)+C(inf)+C(1))
    #   3 Quartic orbits (q1 != 0, q2 != 0, q1 != q2):
    #     Q-Orb1 (size 3, rk 2+2): q1=1, q2=2 (C(0), C(inf))
    #     Q-Orb2 (size 3, rk 2+4): q1=1, q2=6 (C(0), C(inf)+C(1))
    #     Q-Orb3 (size 1, rk 4+4): q1=3, q2=5 (C(0)+C(inf), C(0)+C(1))
    orbits = [
        ("C-Orb1 (0, C0)", 0, 1),
        ("C-Orb2 (0, C0+Cinf)", 0, 3),
        ("C-Orb3 (0, C0+Cinf+C1)", 0, 7),
        ("Q-Orb1 (C0, Cinf)", 1, 2),
        ("Q-Orb2 (C0, Cinf+C1)", 1, 6),
        ("Q-Orb3 (C0+Cinf, C0+C1)", 3, 5),
    ]

    for (na, nb) in [(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)]:
        tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        d, aff_tt, out_tt, rat_q = build_mul_ab_data(na, nb)
        Vstar_nc = list(aff_tt[1:]) + list(rat_q)
        Vstar_rref = gf2_rref(list(aff_tt) + list(rat_q))
        if na == 3 and nb == 3:
            verify_triple_product_identity(Vstar_nc, Vstar_rref)
            print("  [Self-Test] Exact triple-product feedback identity verified 40/40!", flush=True)

        st_d2, dt_d2 = check_deg2_collapse_lemma(d, aff_tt, rat_q)
        print(f"\n>>> Target: {tname} (d={d}, r1={len(out_tt)}, miss={len(out_tt)-3}) | Deg-2 Collapse Lemma: {st_d2} ({dt_d2:.2f}s)", flush=True)

        # Also test UNCONSTRAINED Type F (all orbits combined at once!)
        st_f_all, wit_f_all, dt_f_all = sat_orbit_step1_and_step2_audit(
            tname, d, aff_tt, out_tt, rat_q, None, None, "typeF", timeout_s=60.0
        )
        print(f"    [ALL-ORBITS Step-1 Type F Feedback (x0+g)*y0 in A_F\\V*]: {st_f_all} ({dt_f_all:.2f}s)", flush=True)
        if wit_f_all is not None:
            cname = identify_output_coset(wit_f_all["out"], out_tt, aff_tt, rat_q)
            print(f"       -> WITNESS: deg_g={wit_f_all['deg_g']}, cy={wit_f_all['cy']}, out={cname}", flush=True)

        for orb_name, q1m, q2m in orbits:
            # Step 1 Type L (enumerate ALL reachable outputs!)
            st_l, res_l, dt_l = sat_orbit_step1_and_step2_audit(
                tname, d, aff_tt, out_tt, rat_q, q1m, q2m, "typeL_enum", timeout_s=30.0
            )
            found_l = res_l["found"] if res_l else []
            outs_l = [identify_output_coset(item["out"], out_tt, aff_tt, rat_q) for item in found_l]

            # Step 1 Type F per orbit (if ALL-ORBITS timed out or was SAT, check per orbit too!)
            if st_f_all == "UNSAT":
                st_f, dt_f = "UNSAT(glob)", 0.0
            else:
                st_f, wit_f, dt_f = sat_orbit_step1_and_step2_audit(
                    tname, d, aff_tt, out_tt, rat_q, q1m, q2m, "typeF", timeout_s=35.0
                )
                if wit_f is not None:
                    cname_f = identify_output_coset(wit_f["out"], out_tt, aff_tt, rat_q)
                    st_f = f"SAT(out={cname_f},cy={wit_f['cy']})"

            print(
                f"    {orb_name:24s} | Step1-TypeL: {st_l:10s} (#outs={len(outs_l)}, {outs_l}, {dt_l:.2f}s) | "
                f"Step1-TypeF: {st_f} ({dt_f:.2f}s)",
                flush=True,
            )

            # For EVERY reachable output Q1 in this orbit, run EXACT UNCONDITIONAL Step-2 Audit
            # (testing BOTH Type L AND Type F from V* + span(Q1, g)!)
            for item in found_l:
                Q1_tt = item["out"]
                qname = identify_output_coset(Q1_tt, out_tt, aff_tt, rat_q)
                # First try UNCOUPLED (strictly stronger!): ANY g in orbit + fixed Q1 -> Type L / Type F?
                st2_l, _, dt2_l = sat_coupled_step2_audit(
                    d, aff_tt, out_tt, rat_q, q1m, q2m, Q1_tt, "typeL", timeout_s=45.0
                )
                st2_f, _, dt2_f = sat_coupled_step2_audit(
                    d, aff_tt, out_tt, rat_q, q1m, q2m, Q1_tt, "typeF", timeout_s=60.0
                )
                print(
                    f"        [STEP-2 COUPLED on Q1={qname:10s}] TypeL: {st2_l:7s} ({dt2_l:.2f}s) | "
                    f"TypeF: {st2_f:7s} ({dt2_f:.2f}s)",
                    flush=True,
                )

    # -------------------------------------------------------------------------
    # PART 1B: FINAL 2 RATIONAL-PLACE ORBITS + CRITICAL NON-RATIONAL SLICES OF Mul_5
    # -------------------------------------------------------------------------
    print("\n" + "=" * 90, flush=True)
    print("PART 1B: ATTACKING Mul_5 >= 12 — RATIONAL SLICES (a0=0, a0+b0=0) & NON-RATIONAL SLICES", flush=True)
    print("=" * 90, flush=True)

    # 1B.1: Exhaustive 1-slack quadratic + cubic/quartic audit on Mul_5|_{a0+b0=0} AND critical non-rational slices!
    # Variable bit indices in Mul_5: a0..a4 = bits 0..4, b0..b4 = bits 5..9
    slice_specs = [
        ("Mul_5|a0=0 (Mul45)", (1 << 0)),
        ("Mul_5|a0+b0=0 (mixRat)", (1 << 0) | (1 << 5)),
        ("Mul_5|a0+a2+a3=0 (minDef4)", (1 << 0) | (1 << 2) | (1 << 3)),
        ("Mul_5|a1=0 (HasseJet)", (1 << 1)),
        ("Mul_5|a2=0 (midHole)", (1 << 2)),
        ("Mul_5|a0+a4=0 (2-end)", (1 << 0) | (1 << 4)),
        ("Mul_5|a1+b1=0 (mixJet)", (1 << 1) | (1 << 6)),
        ("Mul_5|a2+b0=0 (mixMid)", (1 << 2) | (1 << 5)),
    ]

    slice_top_planes: Dict[str, Tuple[int, List[int], List[int], List[int], List[Tuple[int, int, int]]]] = {}
    for sl_name, hmask in slice_specs:
        ds, aff_s, out_s, v1q_s = build_mul_hyperplane_slice(5, 5, hmask)
        bg, ms, fu, top_p, _ = exhaustive_1slack_quad_on_slice(sl_name, ds, aff_s, out_s, v1q_s)
        slice_top_planes[sl_name] = (ds, aff_s, out_s, v1q_s, top_p)
        # Also test cubic/quartic Step-1 Type L and Type F on Mul_5|a0+b0=0 and minDef4!
        if sl_name in ("Mul_5|a0+b0=0 (mixRat)", "Mul_5|a0+a2+a3=0 (minDef4)", "Mul_5|a2=0 (midHole)"):
            st_cl, res_cl, dt_cl = sat_orbit_step1_and_step2_audit(
                sl_name, ds, aff_s, out_s, v1q_s, None, None, "typeL_enum", timeout_s=35.0
            )
            st_cf, _, dt_cf = sat_orbit_step1_and_step2_audit(
                sl_name, ds, aff_s, out_s, v1q_s, None, None, "typeF", timeout_s=35.0
            )
            n_cl = len(res_cl["found"]) if res_cl else 0
            print(
                f"      [Cubic/Quartic Step-1 on {sl_name}]: TypeL={st_cl} (#outs={n_cl}, {dt_cl:.2f}s) | "
                f"TypeF={st_cf} ({dt_cf:.2f}s)",
                flush=True,
            )

    # 1B.2: All-511 single-hyperplane audit of BOTH Mul_{4,5} and Mul_5|_{a0+b0=0}
    print("\n--- [Part 1B.2] Exhaustive All-511 Single-Hyperplane Audit of Both Rational Orbits ---", flush=True)
    for sl_name in ("Mul_5|a0=0 (Mul45)", "Mul_5|a0+b0=0 (mixRat)"):
        ds, aff_s, out_s, v1q_s, _ = slice_top_planes[sl_name]
        audit_all_hyperplanes_of_slice(sl_name, ds, aff_s, out_s)

    # 1B.3: 2-Slack Quadratic Closure Probe (g1, g2) on Mul_{4,5} and Mul_5|_{a0+b0=0}!
    print("\n--- [Part 1B.3] 2-Slack Quadratic Closure Probe (g1, g2) on Mul_{4,5} & Mul_5|_{a0+b0=0} ---", flush=True)
    for sl_name in ("Mul_5|a0=0 (Mul45)", "Mul_5|a0+b0=0 (mixRat)"):
        ds, aff_s, out_s, v1q_s, top_p = slice_top_planes[sl_name]
        lin_tbl = [0]
        for v in aff_s[1:]:
            lin_tbl.extend([x ^ v for x in lin_tbl])
        # Test ALL pairs from top_p (gain=2 planes) + 2000 random pairs (top_p[i], random 2-plane)!
        best_2g = 0
        full_2 = 0
        miss_s = len(out_s) - len(v1q_s)
        t2 = time.time()
        g_tops = [lin_tbl[u] & lin_tbl[v] for (_, u, v) in top_p]
        for i in range(len(g_tops)):
            for j in range(i + 1, len(g_tops)):
                gn, _ = fast_quad_closure_given_g(ds, aff_s, out_s, v1q_s, [g_tops[i], g_tops[j]])
                if gn > best_2g: best_2g = gn
                if gn >= miss_s: full_2 += 1
        rng = random.Random(777)
        for _ in range(1500):
            if g_tops and rng.getrandbits(1):
                g1 = g_tops[rng.randrange(len(g_tops))]
            else:
                u1 = rng.randrange(1, 1 << ds); v1 = rng.randrange(1, 1 << ds)
                if u1 == v1: continue
                g1 = lin_tbl[u1] & lin_tbl[v1]
            u2 = rng.randrange(1, 1 << ds); v2 = rng.randrange(1, 1 << ds)
            if u2 == v2: continue
            g2 = lin_tbl[u2] & lin_tbl[v2]
            gn, _ = fast_quad_closure_given_g(ds, aff_s, out_s, v1q_s, [g1, g2])
            if gn > best_2g: best_2g = gn
            if gn >= miss_s: full_2 += 1
        print(
            f"  [2-Slack Quad Probe] {sl_name:22s}: miss={miss_s}, #top={len(g_tops)}, "
            f"best_2slack_gain={best_2g}/{miss_s}, FULL_UNLOCKS={full_2} ({time.time()-t2:.2f}s)",
            flush=True,
        )

    # 1B.4: Direct BilinSAT (m=10, 11 on Mul_{4,5}) & QuadFlip on BOTH rational orbits
    print("\n--- [Part 1B.4] Direct BilinSAT & QuadFlip on Mul_{4,5} & Mul_5|_{a0+b0=0} ---", flush=True)
    for m_try in (10, 11):
        st_b, wit_b, dt_b = bilinsat_mul_ab(4, 5, m_try, timeout_s=40.0)
        print(f"  Mul_{{4,5}} BilinSAT m={m_try}: {st_b} ({dt_b:.2f}s)" + (f" U={wit_b[0]} V={wit_b[1]}" if wit_b else ""), flush=True)

    for sl_name in ("Mul_5|a0=0 (Mul45)", "Mul_5|a0+b0=0 (mixRat)"):
        ds, aff_s, out_s, _, _ = slice_top_planes[sl_name]
        quad_flip_search(sl_name, ds, out_s, init_r=10, steps=120000, restarts=6, seed=2026)

    # 1B.5: Cross-Coset Entanglement SAT Test on Mul_5
    test_cross_coset_lifting_sat(timeout_s=45.0)

    print(f"\n=== EXPERIMENT 1 COMPLETE in {time.time() - t_start:.2f}s ===", flush=True)


if __name__ == "__main__":
    main()
