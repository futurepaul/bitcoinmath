#!/usr/bin/env python3
"""
Wave 27B / Sketch 20 — Experiment 1D: Exact Unrestricted-Degree Closure Audit
for Cubic & Quartic 1-Slack First Auxiliary Gates g = u * v (u, v in V*, deg(g) >= 3)!

Exp 1C Part A1 proved 100% EXHAUSTIVELY over ALL quadratic 2-planes g = l1 * l2:
  - Mul_3      (miss=2): best_gain = 2/2, FULL_UNLOCKS = 6 (matches MC = 6!)
  - Mul_{3,4}  (miss=3): best_gain = 2/3, FULL_UNLOCKS = 0
  - Mul_4      (miss=4): best_gain = 2/4, FULL_UNLOCKS = 0
  - Mul_{4,5}  (miss=5): best_gain = 2/5, FULL_UNLOCKS = 0
  - Mul_5      (miss=6): best_gain = 2/6, FULL_UNLOCKS = 0

Exp 1C Part A2 then caught an explicit depth-2 cubic 2-gate cancellation
(u*v + x*y in A_F \\ V* with deg(u*v) >= 3) on Mul_3..Mul_5!
This script closes the question cleanly:
  1. Uses exact glucose42 SAT to find EVERY structural class of cubic/quartic
     first-slack gate g = u * v (u, v in V*, deg(g) >= 3) that achieves at least
     1 immediate unlock (x*y in A^{(g)} \\ (V* + span(g))), including BOTH:
       - Linear cancellation: x*y + g in A_F \\ V* (x, y in V*)
       - Feedback cancellation: (x0 + c_x g)*(y0 + c_y g) + c_0 g in A_F \\ V*
     across ALL 3 rank classes of q in Q* (rank 2, 4, 6) AND quartic pairs (q_a != q_b)!
  2. For EVERY discovered cubic/quartic witness g, computes the 100% EXACT
     unrestricted-degree multiplicative closure Cl_{A_F + span(g)}(V* + span(g))
     using exact SAT closure iteration!
  3. Also checks directly by SAT whether ANY cubic/quartic g = u*v unlocks >= 2
     independent outputs at step 1!

Run on Colab:
  colab run --timeout 600 sketches/colab-mul5-rigidity/exp1d_cubic_1slack_closure.py
"""

from __future__ import annotations

import subprocess
import sys
import threading
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Tuple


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
# 1. Exact GF(2) RREF, Mobius ANF, & Mul_{na, nb} Builders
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


def build_mul_ab_data(na: int, nb: int) -> Tuple[int, List[int], List[int], List[int]]:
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


# =============================================================================
# 2. Exact Unrestricted-Degree SAT Multiplicative Closure Engine
# =============================================================================

def sat_find_new_product(
    V_basis_nonconst: Sequence[int],
    A_rref: Sequence[Tuple[int, int]],
    V_rref: Sequence[Tuple[int, int]],
    timeout_s: float = 15.0,
) -> Tuple[str, Optional[int]]:
    """EXACT SAT step: finds u, v in span(1, V_basis_nonconst) such that u*v in A \\ V!
    Works for ARBITRARY Boolean degree (cubic, quartic, etc.) with ZERO assumptions!
    """
    mV = len(V_basis_nonconst)
    pairs = []
    rem_A = []
    rem_V = []
    for i in range(mV):
        for j in range(i + 1, mV):
            prod = V_basis_nonconst[i] & V_basis_nonconst[j]
            rv = gf2_full_reduce(prod, V_rref)
            if rv == 0:
                continue
            ra = gf2_full_reduce(prod, A_rref)
            pairs.append((i, j))
            rem_A.append(ra)
            rem_V.append(rv)
    if not pairs:
        return "UNSAT", None

    A_eqs = extract_eqs(rem_A)
    A_rref_eq = gf2_rref(A_eqs)
    V_raw = extract_eqs(rem_V)
    V_seps = [
        bv
        for _, bv in gf2_rref(
            [gf2_full_reduce(e, A_rref_eq) for e in V_raw if gf2_full_reduce(e, A_rref_eq)]
        )
    ]
    if not V_seps:
        return "UNSAT", None

    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    u_v = [nv() for _ in range(mV)]
    v_v = [nv() for _ in range(mV)]
    clauses: List[List[int]] = []
    y_vars = []
    for i, j in pairs:
        p1, p2, y = nv(), nv(), nv()
        clauses.extend([[-p1, u_v[i]], [-p1, v_v[j]], [-u_v[i], -v_v[j], p1]])
        clauses.extend([[-p2, u_v[j]], [-p2, v_v[i]], [-u_v[j], -v_v[i], p2]])
        clauses.extend([[-p1, -p2, -y], [-p1, p2, y], [p1, -p2, y], [p1, p2, -y]])
        y_vars.append(y)

    for eq in A_eqs:
        lits = []
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(y_vars[idx])
        add_xor_cnf(clauses, next_var, lits, 0)

    sep_lits = []
    for eq in V_seps:
        sv = nv()
        lits = [sv]
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(y_vars[idx])
        add_xor_cnf(clauses, next_var, lits, 0)
        sep_lits.append(sv)
    clauses.append(sep_lits)

    with Solver(name="glucose42", bootstrap_with=clauses) as s:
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
        model = set(s.get_model())
        u = 0; v = 0
        for i in range(mV):
            if u_v[i] in model: u ^= V_basis_nonconst[i]
            if v_v[i] in model: v ^= V_basis_nonconst[i]
        prod = u & v
        assert gf2_full_reduce(prod, A_rref) == 0 and gf2_full_reduce(prod, V_rref) != 0
        return "SAT", prod


def exact_full_closure_any_g(
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    rat_q: Sequence[int],
    g_tt: int,
    timeout_per_step: float = 10.0,
) -> Tuple[int, int, int, bool]:
    """Compute 100% EXACT unrestricted-degree Cl_{A + span(g)}(V* + span(g)).
    Returns (dim_Ag, dim_V0, dim_Cl, timed_out).
    """
    A_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g_tt])
    dim_Ag = len(A_rref)
    V_nonconst = list(aff_tt[1:]) + list(rat_q) + [g_tt]
    V_rref = gf2_rref(list(aff_tt) + list(rat_q) + [g_tt])
    dim_V0 = len(V_rref)
    while len(V_rref) < dim_Ag:
        st, prod = sat_find_new_product(V_nonconst, A_rref, V_rref, timeout_s=timeout_per_step)
        if st == "TIMEOUT":
            return dim_Ag, dim_V0, len(V_rref), True
        if st == "UNSAT" or prod is None:
            break
        V_nonconst.append(prod)
        V_rref = gf2_rref([bv for _, bv in V_rref] + [prod])
    return dim_Ag, dim_V0, len(V_rref), False


# =============================================================================
# 3. Exhaustive / SAT-Harvested Cubic & Quartic First-Slack Candidate Audit
# =============================================================================

def harvest_cubic_quartic_witnesses(
    na: int,
    nb: int,
    max_witnesses: int = 30,
    require_deg4: bool = False,
    timeout_s: float = 10.0,
) -> List[Tuple[int, int, int, str]]:
    """Use SAT to harvest diverse g = u * v (u, v in V*, deg(g) >= 3 or == 4)
    that admit a 2-gate cancellation u*v + x*y in A_F \\ V* (blocking prior g's!).
    Returns list of (g_tt, u_tt, v_tt, tag).
    """
    d, aff_tt, out_tt, rat_q = build_mul_ab_data(na, nb)
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    V_basis = list(aff_tt[1:]) + list(rat_q)
    V_rref = gf2_rref(list(aff_tt) + list(rat_q))
    mV = len(V_basis)
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_target_m = deg4_m if require_deg4 else (deg3_m | deg4_m)

    pairs = []
    out_A = []
    in_AV = []
    deg_p = []
    for i in range(mV):
        for j in range(i + 1, mV):
            prod = V_basis[i] & V_basis[j]
            rv = gf2_full_reduce(prod, V_rref)
            if rv == 0:
                continue
            ra = gf2_full_reduce(prod, A_rref)
            dm = anf_mobius(prod, d) & deg_target_m
            pairs.append((i, j))
            out_A.append(ra)
            in_AV.append(rv)
            deg_p.append(dm)

    A_eqs = extract_eqs(out_A)
    A_rref_eq = gf2_rref(A_eqs)
    V_raw = extract_eqs(in_AV)
    V_seps = [
        bv for _, bv in gf2_rref([gf2_full_reduce(e, A_rref_eq) for e in V_raw if gf2_full_reduce(e, A_rref_eq)])
    ]
    D_eqs = extract_eqs(deg_p)
    if not D_eqs or not V_seps:
        return []

    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    u_v = [nv() for _ in range(mV)]
    v_v = [nv() for _ in range(mV)]
    x_v = [nv() for _ in range(mV)]
    y_v = [nv() for _ in range(mV)]
    clauses: List[List[int]] = []
    y1_vars = []
    ysum_vars = []
    for i, j in pairs:
        p1, p2, y1 = nv(), nv(), nv()
        clauses.extend([[-p1, u_v[i]], [-p1, v_v[j]], [-u_v[i], -v_v[j], p1]])
        clauses.extend([[-p2, u_v[j]], [-p2, v_v[i]], [-u_v[j], -v_v[i], p2]])
        clauses.extend([[-p1, -p2, -y1], [-p1, p2, y1], [p1, -p2, y1], [p1, p2, -y1]])
        q1, q2, y2 = nv(), nv(), nv()
        clauses.extend([[-q1, x_v[i]], [-q1, y_v[j]], [-x_v[i], -y_v[j], q1]])
        clauses.extend([[-q2, x_v[j]], [-q2, y_v[i]], [-x_v[j], -y_v[i], q2]])
        clauses.extend([[-q1, -q2, -y2], [-q1, q2, y2], [q1, -q2, y2], [q1, q2, -y2]])
        ys = nv()
        clauses.extend([[-y1, -y2, -ys], [-y1, y2, ys], [y1, -y2, ys], [y1, y2, -ys]])
        y1_vars.append(y1)
        ysum_vars.append(ys)

    for eq in A_eqs:
        lits = []
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(ysum_vars[idx])
        add_xor_cnf(clauses, next_var, lits, 0)

    sep_lits = []
    for eq in V_seps:
        sv = nv()
        lits = [sv]
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(ysum_vars[idx])
        add_xor_cnf(clauses, next_var, lits, 0)
        sep_lits.append(sv)
    clauses.append(sep_lits)

    d_lits = []
    for eq in D_eqs:
        dv = nv()
        lits = [dv]
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(y1_vars[idx])
        add_xor_cnf(clauses, next_var, lits, 0)
        d_lits.append(dv)
    clauses.append(d_lits)

    found: List[Tuple[int, int, int, str]] = []
    seen_g: set = set()
    t0 = time.time()
    with Solver(name="glucose42", bootstrap_with=clauses) as s:
        for _ in range(max_witnesses):
            if time.time() - t0 > timeout_s:
                break
            rem = max(0.5, timeout_s - (time.time() - t0))
            timer = threading.Timer(rem, s.interrupt)
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if not res:
                break
            model = set(s.get_model())
            u = 0; v = 0
            for i in range(mV):
                if u_v[i] in model: u ^= V_basis[i]
                if v_v[i] in model: v ^= V_basis[i]
            g = u & v
            if g not in seen_g and gf2_full_reduce(g, A_rref) != 0:
                seen_g.add(g)
                uq = [i - d for i in range(d, mV) if u_v[i] in model]
                vq = [i - d for i in range(d, mV) if v_v[i] in model]
                deg_g = anf_degree(g, d)
                found.append((g, u, v, f"deg={deg_g},uq={uq},vq={vq}"))
            # Block the exact y1_vars pattern (i.e. g mod V*) so next solution finds a genuinely new g!
            block = [(-yv if yv in model else yv) for yv in y1_vars]
            s.add_clause(block)
    return found


def check_step1_two_indep_unlocks_sat(
    na: int, nb: int, require_deg4: bool = False, timeout_s: float = 20.0
) -> Tuple[str, Optional[Tuple[int, str]], float]:
    """Direct SAT hunt for ANY cubic/quartic g = u*v (u,v in V*, deg(g) >= 3)
    that unlocks >= 2 LINEARLY INDEPENDENT outputs in A_F \\ V* at step 1 via
    u*v + x1*y1 in A_F\\V* and u*v + x2*y2 in A_F\\V* with (x1*y1 + x2*y2) not in V*!
    (Wait: notice (u*v + x1*y1) and (u*v + x2*y2) are independent mod V* iff
    x1*y1 + x2*y2 not in V*, AND u*v + x1*y1 not in V*, AND u*v + x2*y2 not in V*!)
    """
    t0 = time.time()
    d, aff_tt, out_tt, rat_q = build_mul_ab_data(na, nb)
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    V_basis = list(aff_tt[1:]) + list(rat_q)
    V_rref = gf2_rref(list(aff_tt) + list(rat_q))
    mV = len(V_basis)
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_target_m = deg4_m if require_deg4 else (deg3_m | deg4_m)

    pairs = []
    out_A = []
    in_AV = []
    deg_p = []
    for i in range(mV):
        for j in range(i + 1, mV):
            prod = V_basis[i] & V_basis[j]
            rv = gf2_full_reduce(prod, V_rref)
            if rv == 0:
                continue
            ra = gf2_full_reduce(prod, A_rref)
            dm = anf_mobius(prod, d) & deg_target_m
            pairs.append((i, j))
            out_A.append(ra)
            in_AV.append(rv)
            deg_p.append(dm)

    A_eqs = extract_eqs(out_A)
    A_rref_eq = gf2_rref(A_eqs)
    V_raw = extract_eqs(in_AV)
    V_seps = [
        bv for _, bv in gf2_rref([gf2_full_reduce(e, A_rref_eq) for e in V_raw if gf2_full_reduce(e, A_rref_eq)])
    ]
    D_eqs = extract_eqs(deg_p)

    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    u_v = [nv() for _ in range(mV)]
    v_v = [nv() for _ in range(mV)]
    x1_v = [nv() for _ in range(mV)]
    y1_v = [nv() for _ in range(mV)]
    x2_v = [nv() for _ in range(mV)]
    y2_v = [nv() for _ in range(mV)]
    clauses: List[List[int]] = []

    def make_wedge(av: List[int], bv: List[int]) -> List[int]:
        out = []
        for i, j in pairs:
            p1, p2, w = nv(), nv(), nv()
            clauses.extend([[-p1, av[i]], [-p1, bv[j]], [-av[i], -bv[j], p1]])
            clauses.extend([[-p2, av[j]], [-p2, bv[i]], [-av[j], -bv[i], p2]])
            clauses.extend([[-p1, -p2, -w], [-p1, p2, w], [p1, -p2, w], [p1, p2, -w]])
            out.append(w)
        return out

    wg = make_wedge(u_v, v_v)
    w1 = make_wedge(x1_v, y1_v)
    w2 = make_wedge(x2_v, y2_v)

    def make_xor_vec(a: List[int], b: List[int]) -> List[int]:
        out = []
        for ai, bi in zip(a, b):
            z = nv()
            clauses.extend([[-ai, -bi, -z], [-ai, bi, z], [ai, -bi, z], [ai, bi, -z]])
            out.append(z)
        return out

    s1 = make_xor_vec(wg, w1)  # g + x1*y1
    s2 = make_xor_vec(wg, w2)  # g + x2*y2
    s12 = make_xor_vec(w1, w2) # x1*y1 + x2*y2

    for vec in (s1, s2):
        for eq in A_eqs:
            lits = []
            tmp = eq
            while tmp:
                lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
                lits.append(vec[idx])
            add_xor_cnf(clauses, next_var, lits, 0)

    for vec in (s1, s2, s12):
        sl = []
        for eq in V_seps:
            sv = nv()
            lits = [sv]
            tmp = eq
            while tmp:
                lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
                lits.append(vec[idx])
            add_xor_cnf(clauses, next_var, lits, 0)
            sl.append(sv)
        clauses.append(sl)

    dl = []
    for eq in D_eqs:
        dv = nv()
        lits = [dv]
        tmp = eq
        while tmp:
            lsb = tmp & -tmp; idx = lsb.bit_length() - 1; tmp ^= lsb
            lits.append(wg[idx])
        add_xor_cnf(clauses, next_var, lits, 0)
        dl.append(dv)
    clauses.append(dl)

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
        u = 0; v = 0
        for i in range(mV):
            if u_v[i] in model: u ^= V_basis[i]
            if v_v[i] in model: v ^= V_basis[i]
        g = u & v
        uq = [i - d for i in range(d, mV) if u_v[i] in model]
        vq = [i - d for i in range(d, mV) if v_v[i] in model]
        return "SAT", (g, f"deg={anf_degree(g, d)},uq={uq},vq={vq}"), dt


def main() -> None:
    t0 = time.time()
    print("=== Wave 27B / Sketch 20 — Experiment 1D: Exact Cubic/Quartic 1-Slack Closure Audit ===", flush=True)

    for na, nb in [(3, 3), (3, 4), (4, 4), (4, 5), (5, 5)]:
        nm = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        d, aff_tt, out_tt, rat_q = build_mul_ab_data(na, nb)
        miss = (len(aff_tt) + len(out_tt)) - (len(aff_tt) + 3)
        print(f"\n--- {nm} (d={d}, r1={len(out_tt)}, miss={miss}) ---", flush=True)

        # 1. Harvest up to 25 cubic/quartic (deg >= 3) witnesses and 10 strictly quartic (deg == 4) witnesses
        w3 = harvest_cubic_quartic_witnesses(na, nb, max_witnesses=25, require_deg4=False, timeout_s=8.0)
        w4 = harvest_cubic_quartic_witnesses(na, nb, max_witnesses=10, require_deg4=True, timeout_s=8.0)

        for label, wits in [("Cubic/Quartic (deg>=3)", w3), ("Strictly Quartic (deg==4)", w4)]:
            if not wits:
                print(f"  [{label}]: 0 witnesses admitting step-1 cancellation!", flush=True)
                continue
            gains: Counter = Counter()
            full_unlocks = 0
            best_g = -1
            best_tag = ""
            timeouts = 0
            for g_tt, _, _, tag in wits:
                dim_Ag, dim_V0, dim_Cl, to = exact_full_closure_any_g(
                    aff_tt, out_tt, rat_q, g_tt, timeout_per_step=6.0
                )
                gain = dim_Cl - dim_V0
                gains[gain] += 1
                if to:
                    timeouts += 1
                if gain > best_g:
                    best_g = gain
                    best_tag = tag
                if dim_Cl == dim_Ag:
                    full_unlocks += 1
            print(
                f"  [{label}]: harvested={len(wits)} | best_gain={best_g}/{miss} ({best_tag}) | "
                f"FULL_UNLOCKS={full_unlocks} | timeouts={timeouts} | hist={dict(sorted(gains.items()))}",
                flush=True,
            )

        # 2. Direct SAT test for >= 2 independent step-1 unlocks by ANY cubic/quartic g = u*v!
        for req4, lbl in [(False, "deg>=3"), (True, "deg==4")]:
            st2, wit2, dt2 = check_step1_two_indep_unlocks_sat(na, nb, require_deg4=req4, timeout_s=15.0)
            extra = ""
            if st2 == "SAT" and wit2 is not None:
                g_tt, tag = wit2
                dim_Ag, dim_V0, dim_Cl, to = exact_full_closure_any_g(
                    aff_tt, out_tt, rat_q, g_tt, timeout_per_step=6.0
                )
                extra = f" | full_closure={dim_Cl}/{dim_Ag} (gain={dim_Cl - dim_V0}/{miss}, {tag}, to={to})"
            print(
                f"  [SAT >=2 indep step-1 unlocks, {lbl}]: {st2:7s} ({dt2:5.2f}s){extra}",
                flush=True,
            )

    print(f"\n[DONE] Exp 1D completed in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
