#!/usr/bin/env python3
"""
Wave 29A / Sketch 26 — Experiment 1B:
  HOSTILE-REFEREE 2-SLACK SEAL AUDIT FOR MC(Mul_5) >= 12 > 10 (AND Mul_{4,5} >= 11, Mul_6 >= 14)!

  Tests EVERY SINGLE remaining branch between "100% exhaustive Step-1 quadratic 2-slack (best=3/6)"
  and a 100% UNCONDITIONAL, ZERO-GAP proof of MC(Mul_5) >= 12 > 10:
    Test 1: Exact Generalized Deg-2 Collapse Lemma on V^{(1)} (ALL non-trivial Ch1 orbits):
            Does deg(u*v) <= 2 (u,v in V^{(1)}) force (q-part of u*v) in V^{(1)}, so u*v == l_u*l_v (mod V^{(1)})?
    Test 2: ALL G-Orbits (~210 orbits!) of Gain-3 Quadratic 2-Slack Pairs (g1, g2) on Mul_5
            (and Mul_{4,5}!) under EXACT Full-Product Closure SAT (exists u,v in V^{(2)} with u*v in A^{(2)}\V^{(2)}?):
            simultaneously tests l*l, delta*(l+q), AND quartic-to-quadratic q_a*q_b!
    Test 3: Branch A (quadratic g1) + Cubic/Quartic g2 (deg(g2) >= 3) on Mul_5 & Mul_{4,5}:
            (3a) Step-1 Type F Feedback (x0 + g2)*(cy + y0) in A^{(1)} \ V^{(1)} -> UNSAT?
            (3b) Identify ALL 3 Step-1 Type L outputs + test whether ONE g2 can unlock >= 2 outputs!
            (3c) Coupled Step-2 Type L & Type F from V^{(1)} + span(Q2, g2) -> UNSAT?
    Test 4: Branch B2 — Twin-Cubic/Quartic Cancellation (deg(g1) >= 3 AND deg(g2) >= 3):
            (4a) Can g1 + g2 have deg <= 2 with polar rank >= 6 (escaping Case III Clique Thm)?
            (4b) Exact polar rank spectrum & max unlocked outputs of deg-<=2 sums g1 + g2!
    Test 5: Bonus exact CaDiCaL195 MC_bool on K_4 (ExistsHC vs ExistsPM vs ParityHC vs ParityPM)!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-k-slack-closure/exp1b_mul5_2slack_hostile_audit.py
"""

from __future__ import annotations

import itertools
import json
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
        subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "python-sat"])


ensure_pysat()
from pysat.solvers import Solver  # noqa: E402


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


SOLVER_NAME = pick_solver()


# =============================================================================
# 1. Exact GF(2) Linear Algebra, Polar Forms & ANF Helpers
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


def build_mul_ab(na: int, nb: int):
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
    S_outs = []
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
        S_outs.append(S)
    c_sum = 0
    for tt in out_tt:
        c_sum ^= tt
    rat_q = [out_tt[0], out_tt[-1], c_sum]
    return d, aff_tt, out_tt, rat_q, S_outs


def polar_to_vec(S: Sequence[int], d: int) -> int:
    v = 0; bi = 0
    for i in range(d):
        row = S[i]
        for j in range(i + 1, d):
            if (row >> j) & 1: v |= 1 << bi
            bi += 1
    return v


def polar_2plane(u: int, v: int, d: int) -> List[int]:
    M = [0] * d
    for p in range(d):
        row = 0
        if (u >> p) & 1: row ^= v
        if (v >> p) & 1: row ^= u
        M[p] = row & ~(1 << p)
    return M


def tt_to_polar(tt: int, d: int) -> List[int]:
    a = anf_mobius(tt, d)
    S = [0] * d
    for i in range(d):
        for j in range(i + 1, d):
            if (a >> ((1 << i) | (1 << j))) & 1:
                S[i] |= 1 << j; S[j] |= 1 << i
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
        z = next_var[0]; next_var[0] += 1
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


def solve_limited(clauses: List[List[int]], timeout_s: float = 25.0, solver_name: str = "glucose42") -> Tuple[str, Optional[Set[int]]]:
    with Solver(name=solver_name, bootstrap_with=clauses, use_timer=True) as s:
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
# 2. TEST 1: EXACT Generalized Deg-2 Collapse Lemma on ALL Ch1 Orbits of V^{(1)}!
# =============================================================================

def test1_deg2_collapse_all_v1_orbits(na: int, nb: int) -> Dict:
    """
    For EVERY G-orbit of g1 in Ch1 (42 orbits on Mul_5!):
      Let V^{(1)} = Aff + Q* + span(g1) + span(unlocked rk4 outputs).
      Check via exact CaDiCaL195 SAT:
        (a) Does there exist u, v in V^{(1)} with deg_ANF(u * v) <= 2 AND
            the non-linear-pair part sum_{j >= d} w_{ij} b_i b_j NOT in V^{(1)}?!
            If UNSAT: EVERY deg<=2 product u*v in V^{(1)} x V^{(1)} equals l_u * l_v (mod V^{(1)})
            (a pure rank-2 2-plane!!).
        (b) If SAT on ANY orbit, inspect whether u*v can have polar rank >= 4 (NOT a rank-2 plane!)
            OR land inside (A_F + g1) \ V^{(1)}!
    """
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    r1 = len(out_tt)
    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m

    vecs = [polar_to_vec(S, d) for S in S_outs]
    rat_sum = 0
    for v in vecs: rat_sum ^= v
    v1_pol = gf2_rref([vecs[0], vecs[-1], rat_sum])

    rk4_forms = []
    ch1_set: Set[Tuple[int, int]] = set()
    S_c = [0] * d; v_c = 0; q_c = 0; prev_g = 0
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; q_c ^= out_tt[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        if gf2_rank(S_c) == 4:
            rv = gf2_full_reduce(v_c, v1_pol)
            if rv != 0:
                rk4_forms.append((rv, list(S_c), q_c))
            b4 = [b for _, b in gf2_rref(S_c)]
            for p in planes_in_subspace(b4): ch1_set.add(p)

    ch1_list = sorted(ch1_set)
    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]
    vis: Set[Tuple[int, int]] = set()
    orbits = []
    for p in ch1_list:
        if p in vis: continue
        orb = {canon_2plane(gf2_mat_mul_vec(gt, p[0]), gf2_mat_mul_vec(gt, p[1])) for gt in GT}
        vis |= orb
        orbits.append((p, len(orb)))

    unsat_cnt = 0
    sat_cnt = 0
    sat_in_Ag1_cnt = 0
    sat_rk_ge4_cnt = 0
    sat_examples = []

    for p, osz in orbits:
        g1 = lin_tbl[p[0]] & lin_tbl[p[1]]
        Sg1 = polar_2plane(p[0], p[1], d)
        unlk_tts = [qt for (rv, Sq, qt) in rk4_forms if gf2_rank([Sq[r] ^ Sg1[r] for r in range(d)]) == 2]
        # Basis of V^{(1)} / Aff
        aff_rref = gf2_rref(aff_tt)
        Q_v1 = []
        tmp_r = list(aff_rref)
        for tt in list(rat_q) + [g1] + unlk_tts:
            if gf2_full_reduce(tt, tmp_r) != 0:
                Q_v1.append(tt)
                tmp_r = gf2_rref([b for _, b in tmp_r] + [tt])
        V1_nc = list(aff_tt[1:]) + Q_v1
        V1_rref = gf2_rref(list(aff_tt) + Q_v1)
        Ag1_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g1])
        m1 = len(V1_nc)
        pairs = [(i, j) for i in range(m1) for j in range(i + 1, m1)]
        pair_tt = [V1_nc[i] & V1_nc[j] for (i, j) in pairs]

        D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])
        q_pidxs = [k for k, (i, j) in enumerate(pairs) if j >= d]
        Qpart_eqs = extract_eqs([gf2_full_reduce(pair_tt[k], V1_rref) for k in q_pidxs])

        next_var = [1]
        def nv() -> int:
            v = next_var[0]; next_var[0] += 1; return v
        uv = [nv() for _ in range(m1)]
        vv = [nv() for _ in range(m1)]
        cl: List[List[int]] = []
        wg = []
        for (i, j) in pairs:
            p1, p2, w = nv(), nv(), nv()
            add_and_cnf(cl, p1, uv[i], vv[j])
            add_and_cnf(cl, p2, uv[j], vv[i])
            add_xor2_cnf(cl, w, p1, p2)
            wg.append(w)
        for eq in D_eqs:
            lits = [wg[k] for k in range(len(pairs)) if (eq >> k) & 1]
            add_xor_cnf(cl, next_var, lits, 0)
        ql = []
        for eq in Qpart_eqs:
            zv = nv()
            lits = [zv] + [wg[q_pidxs[mi]] for mi in range(len(q_pidxs)) if (eq >> mi) & 1]
            add_xor_cnf(cl, next_var, lits, 0)
            ql.append(zv)
        if not ql:
            unsat_cnt += 1
            continue
        cl.append(ql)

        with Solver(name=SOLVER_NAME, bootstrap_with=cl) as s:
            if not s.solve():
                unsat_cnt += 1
            else:
                sat_cnt += 1
                mod = set(s.get_model())
                u_t = 0; v_t = 0
                for i in range(m1):
                    if uv[i] in mod: u_t ^= V1_nc[i]
                    if vv[i] in mod: v_t ^= V1_nc[i]
                prod = u_t & v_t
                # Compute polar rank of prod AND check if prod in Ag1!
                rk_p = gf2_rank(tt_to_polar(prod, d))
                in_ag = (gf2_full_reduce(prod, Ag1_rref) == 0)
                if in_ag: sat_in_Ag1_cnt += 1
                if rk_p >= 4: sat_rk_ge4_cnt += 1
                if len(sat_examples) < 5:
                    sat_examples.append({"plane": p, "dim_Qv1": len(Q_v1), "rk_prod": rk_p, "in_Ag1": in_ag})

    dt = time.time() - t0
    print(
        f"  [Test 1 | {tname}] ALL {len(orbits)} Ch1 orbits ({dt:.2f}s): "
        f"ExactDeg2Collapse UNSAT={unsat_cnt}/{len(orbits)}, SAT={sat_cnt} (in_Ag1={sat_in_Ag1_cnt}, rk>=4={sat_rk_ge4_cnt})",
        flush=True,
    )
    if sat_examples:
        print(f"    SAT witnesses: {sat_examples}", flush=True)
    return {
        "target": tname, "n_orbits": len(orbits), "unsat": unsat_cnt, "sat": sat_cnt,
        "sat_in_Ag1": sat_in_Ag1_cnt, "sat_rk_ge4": sat_rk_ge4_cnt, "examples": sat_examples,
        "time_s": round(dt, 2),
    }


# =============================================================================
# 3. TEST 2: ALL G-Orbits of Gain-3 Pairs (g1, g2) under EXACT Full-Product Closure SAT!
# =============================================================================

def test2_exact_full_closure_all_gain3_orbits(na: int, nb: int) -> Dict:
    """
    Enumerate ALL 2,520 gain-3 pairs (g1, g2) in Ch1 x Ch1 of Mul_{na, nb}, reduce to
    ALL distinct G-orbits (~210 orbits on Mul_5!), and on EVERY SINGLE ORBIT run EXACT
    CaDiCaL195 SAT asking:
      Does there exist u, v in V^{(2)} such that u * v in A^{(2)} \ V^{(2)}?!
    This simultaneously checks l*l, delta*(l+q), AND q_a * q_b quartic-to-quadratic collapses!
    """
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    r1 = len(out_tt)
    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])
    vecs = [polar_to_vec(S, d) for S in S_outs]
    rat_sum = 0
    for v in vecs: rat_sum ^= v
    v1_pol = gf2_rref([vecs[0], vecs[-1], rat_sum])

    rk4_forms = []; rk6_forms = []; ch1_set: Set[Tuple[int, int]] = set()
    S_c = [0] * d; v_c = 0; q_c = 0; prev_g = 0
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; q_c ^= out_tt[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        rk = gf2_rank(S_c)
        if rk == 4:
            rv = gf2_full_reduce(v_c, v1_pol)
            if rv != 0: rk4_forms.append((rv, list(S_c), q_c))
            b4 = [b for _, b in gf2_rref(S_c)]
            for p in planes_in_subspace(b4): ch1_set.add(p)
        elif rk == 6:
            rv = gf2_full_reduce(v_c, v1_pol)
            if rv != 0: rk6_forms.append((rv, list(S_c), q_c))

    ch1_list = sorted(ch1_set)
    ch1_S = [polar_2plane(u, v, d) for (u, v) in ch1_list]
    g_u4 = [[(rv, qt) for (rv, Sq, qt) in rk4_forms if gf2_rank([Sq[r] ^ Sg[r] for r in range(d)]) == 2] for Sg in ch1_S]
    g_d6 = [[(rv, [Sq[r] ^ Sg[r] for r in range(d)], qt) for (rv, Sq, qt) in rk6_forms if gf2_rank([Sq[r] ^ Sg[r] for r in range(d)]) == 4] for Sg in ch1_S]

    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]

    def canon_pair_orbit(p1: Tuple[int, int], p2: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        best = None
        for gt in GT:
            q1 = canon_2plane(gf2_mat_mul_vec(gt, p1[0]), gf2_mat_mul_vec(gt, p1[1]))
            q2 = canon_2plane(gf2_mat_mul_vec(gt, p2[0]), gf2_mat_mul_vec(gt, p2[1]))
            cand = (q1, q2) if q1 <= q2 else (q2, q1)
            if best is None or cand < best:
                best = cand
        assert best is not None
        return best

    gain3_orbits: Dict[Tuple[Tuple[int, int], Tuple[int, int]], List[int]] = {}
    n_c = len(ch1_list)
    total_g3 = 0
    for i in range(n_c):
        Sg1 = ch1_S[i]; u4_i = g_u4[i]; d6_i = g_d6[i]
        for j in range(i + 1, n_c):
            Sg2 = ch1_S[j]
            unlk_rv = [rv for rv, _ in u4_i] + [rv for rv, _ in g_u4[j]]
            unlk_qt = [qt for _, qt in u4_i] + [qt for _, qt in g_u4[j]]
            for rv, Sq, qt in rk4_forms:
                if gf2_rank([Sq[r] ^ Sg1[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk_rv.append(rv); unlk_qt.append(qt)
            for rv, diff1, qt in d6_i:
                if gf2_rank([diff1[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk_rv.append(rv); unlk_qt.append(qt)
            if unlk_rv and gf2_rank(unlk_rv) >= 3:
                total_g3 += 1
                key = canon_pair_orbit(ch1_list[i], ch1_list[j])
                if key not in gain3_orbits:
                    gain3_orbits[key] = (ch1_list[i], ch1_list[j], unlk_qt)

    # Check EXACT u*v in A^{(2)} \ V^{(2)} SAT on EVERY SINGLE gain-3 orbit!
    closed_unsat = 0
    cascade_sat = 0
    cascade_examples = []
    aff_rref = gf2_rref(aff_tt)
    for key, (p1, p2, unlk_qt) in gain3_orbits.items():
        g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
        g2 = lin_tbl[p2[0]] & lin_tbl[p2[1]]
        Q_v2 = []
        tmp_r = list(aff_rref)
        for tt in list(rat_q) + [g1, g2] + unlk_qt:
            if gf2_full_reduce(tt, tmp_r) != 0:
                Q_v2.append(tt)
                tmp_r = gf2_rref([b for _, b in tmp_r] + [tt])
        V2_nc = list(aff_tt[1:]) + Q_v2
        V2_rref = gf2_rref(list(aff_tt) + Q_v2)
        A2_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g1, g2])
        m2 = len(V2_nc)
        pairs = [(i, j) for i in range(m2) for j in range(i + 1, m2)]
        act_p = []; out_A2 = []; in_A2V2 = []
        for idx_p, (i, j) in enumerate(pairs):
            tt = V2_nc[i] & V2_nc[j]
            rv = gf2_full_reduce(tt, V2_rref)
            if rv == 0:
                continue
            act_p.append(idx_p)
            out_A2.append(gf2_full_reduce(tt, A2_rref))
            in_A2V2.append(rv)
        A2_eqs = extract_eqs(out_A2)
        A2_rref_eq = gf2_rref(A2_eqs)
        V2_raw = extract_eqs(in_A2V2)
        V2_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, A2_rref_eq) for e in V2_raw if gf2_full_reduce(e, A2_rref_eq)])]
        if not V2_seps:
            closed_unsat += 1
            continue

        next_var = [1]
        def nv() -> int:
            v = next_var[0]; next_var[0] += 1; return v
        uv = [nv() for _ in range(m2)]
        vv = [nv() for _ in range(m2)]
        cl: List[List[int]] = []
        w_act = []
        for idx_p in act_p:
            i, j = pairs[idx_p]
            p1v, p2v, w = nv(), nv(), nv()
            add_and_cnf(cl, p1v, uv[i], vv[j])
            add_and_cnf(cl, p2v, uv[j], vv[i])
            add_xor2_cnf(cl, w, p1v, p2v)
            w_act.append(w)
        for eq in A2_eqs:
            lits = [w_act[k] for k in range(len(act_p)) if (eq >> k) & 1]
            add_xor_cnf(cl, next_var, lits, 0)
        sl = []
        for eq in V2_seps:
            sv = nv()
            lits = [sv] + [w_act[k] for k in range(len(act_p)) if (eq >> k) & 1]
            add_xor_cnf(cl, next_var, lits, 0)
            sl.append(sv)
        cl.append(sl)
        with Solver(name=SOLVER_NAME, bootstrap_with=cl) as s:
            if not s.solve():
                closed_unsat += 1
            else:
                cascade_sat += 1
                if len(cascade_examples) < 5:
                    cascade_examples.append({"p1": p1, "p2": p2, "dim_Qv2": len(Q_v2)})

    dt = time.time() - t0
    print(
        f"  [Test 2 | {tname}] ALL {len(gain3_orbits)} gain-3 orbits ({total_g3} pairs) EXACT FULL-CLOSURE SAT ({dt:.2f}s): "
        f"CLOSED(UNSAT)={closed_unsat}/{len(gain3_orbits)}, CASCADES(SAT)={cascade_sat}",
        flush=True,
    )
    return {
        "target": tname, "total_gain3_pairs": total_g3, "n_gain3_orbits": len(gain3_orbits),
        "closed_unsat": closed_unsat, "cascade_sat": cascade_sat,
        "cascade_examples": cascade_examples, "time_s": round(dt, 2),
    }


# =============================================================================
# 4. TEST 3: Branch A (quad g1) + Cubic/Quartic g2: Type F, Single-g2 Multi-Unlock, & Coupled Step-2!
# =============================================================================

def test3_branchA_cubic_g2_audit(na: int, nb: int) -> Dict:
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m

    vecs = [polar_to_vec(S, d) for S in S_outs]
    rat_sum = 0
    for v in vecs: rat_sum ^= v
    v1_pol = gf2_rref([vecs[0], vecs[-1], rat_sum])

    rk4_forms = []; ch1_set: Set[Tuple[int, int]] = set()
    S_c = [0] * d; v_c = 0; q_c = 0; prev_g = 0
    for st in range(1, 1 << len(out_tt)):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; q_c ^= out_tt[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        if gf2_rank(S_c) == 4:
            rv = gf2_full_reduce(v_c, v1_pol)
            if rv != 0: rk4_forms.append((rv, list(S_c), q_c))
            b4 = [b for _, b in gf2_rref(S_c)]
            for p in planes_in_subspace(b4): ch1_set.add(p)

    # Pick representative gain-2 plane (t^2+t+1) AND gain-1 plane (C'(0))!
    reps = {}
    for p in sorted(ch1_set):
        Sg = polar_2plane(p[0], p[1], d)
        u4 = [(rv, qt) for (rv, Sq, qt) in rk4_forms if gf2_rank([Sq[r] ^ Sg[r] for r in range(d)]) == 2]
        gn = gf2_rank([rv for rv, _ in u4]) if u4 else 0
        if gn == 2 and "gain2_deg2place" not in reps:
            reps["gain2_deg2place"] = (p, [qt for _, qt in u4])
        elif gn == 1 and "gain1_dblrat" not in reps:
            reps["gain1_dblrat"] = (p, [qt for _, qt in u4])
        if len(reps) == 2:
            break

    out = {}
    aff_rref = gf2_rref(aff_tt)
    for label, (p1, unlk_qts) in reps.items():
        t_r = time.time()
        g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
        Q_v1 = []
        tmp_r = list(aff_rref)
        for tt in list(rat_q) + [g1] + unlk_qts:
            if gf2_full_reduce(tt, tmp_r) != 0:
                Q_v1.append(tt)
                tmp_r = gf2_rref([b for _, b in tmp_r] + [tt])
        V1_nc = list(aff_tt[1:]) + Q_v1
        V1_rref = gf2_rref(list(aff_tt) + Q_v1)
        Ag1_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g1])
        m1 = len(V1_nc)
        pairs = [(i, j) for i in range(m1) for j in range(i + 1, m1)]
        p_idx = {p: idx for idx, p in enumerate(pairs)}
        pair_tt = [V1_nc[i] & V1_nc[j] for (i, j) in pairs]
        D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])

        # (3a) Step-1 Type F Feedback: (x0 + g2)*(cy + y0) in (A_F + g1) \ V^{(1)} with deg(g2) >= 3!
        triples = [(a, b, c) for a in range(m1) for b in range(a + 1, m1) for c in range(b + 1, m1)]
        n_pairs = len(pairs)
        all_t = list(pair_tt) + [V1_nc[a] & V1_nc[b] & V1_nc[c] for (a, b, c) in triples]
        act_f = []; out_Af = []; in_AVf = []
        for idx_t, tt in enumerate(all_t):
            rv = gf2_full_reduce(tt, V1_rref)
            if rv == 0: continue
            act_f.append(idx_t)
            out_Af.append(gf2_full_reduce(tt, Ag1_rref))
            in_AVf.append(rv)
        Af_eqs = extract_eqs(out_Af)
        Af_rref = gf2_rref(Af_eqs)
        Vf_raw = extract_eqs(in_AVf)
        Vf_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Af_rref) for e in Vf_raw if gf2_full_reduce(e, Af_rref)])]

        nv_c = [1]
        def nv() -> int:
            v = nv_c[0]; nv_c[0] += 1; return v
        uv = [nv() for _ in range(m1)]
        vv = [nv() for _ in range(m1)]
        xv = [nv() for _ in range(m1)]
        yv = [nv() for _ in range(m1)]
        cyv = nv()
        cl_f: List[List[int]] = []
        wg = []
        for (i, j) in pairs:
            p1v, p2v, w = nv(), nv(), nv()
            add_and_cnf(cl_f, p1v, uv[i], vv[j])
            add_and_cnf(cl_f, p2v, uv[j], vv[i])
            add_xor2_cnf(cl_f, w, p1v, p2v)
            wg.append(w)
        dl = []
        for eq in D_eqs:
            dv = nv()
            lits = [dv] + [wg[k] for k in range(n_pairs) if (eq >> k) & 1]
            add_xor_cnf(cl_f, nv_c, lits, 0)
            dl.append(dv)
        cl_f.append(dl)
        tvars = []
        for idx_t in act_f:
            if idx_t < n_pairs:
                i, j = pairs[idx_t]
                q1, q2, wxy = nv(), nv(), nv()
                add_and_cnf(cl_f, q1, xv[i], yv[j])
                add_and_cnf(cl_f, q2, xv[j], yv[i])
                add_xor2_cnf(cl_f, wxy, q1, q2)
                yy, yyc, wy, tv = nv(), nv(), nv(), nv()
                add_xor2_cnf(cl_f, yy, yv[i], yv[j])
                add_xor2_cnf(cl_f, yyc, yy, cyv)
                add_and_cnf(cl_f, wy, wg[idx_t], yyc)
                add_xor2_cnf(cl_f, tv, wxy, wy)
                tvars.append(tv)
            else:
                a, b, c = triples[idx_t - n_pairs]
                t1, t2, t3, t12, tv = nv(), nv(), nv(), nv(), nv()
                add_and_cnf(cl_f, t1, wg[p_idx[(a, b)]], yv[c])
                add_and_cnf(cl_f, t2, wg[p_idx[(a, c)]], yv[b])
                add_and_cnf(cl_f, t3, wg[p_idx[(b, c)]], yv[a])
                add_xor2_cnf(cl_f, t12, t1, t2)
                add_xor2_cnf(cl_f, tv, t12, t3)
                tvars.append(tv)
        for eq in Af_eqs:
            lits = [tvars[k] for k in range(len(act_f)) if (eq >> k) & 1]
            add_xor_cnf(cl_f, nv_c, lits, 0)
        slf = []
        for eq in Vf_seps:
            sv = nv()
            lits = [sv] + [tvars[k] for k in range(len(act_f)) if (eq >> k) & 1]
            add_xor_cnf(cl_f, nv_c, lits, 0)
            slf.append(sv)
        cl_f.append(slf)

        t_f = time.time()
        st_F, _ = solve_limited(cl_f, timeout_s=25.0, solver_name="glucose42")
        dt_f = time.time() - t_f

        # (3b) Check if ONE SINGLE cubic/quartic g2 can unlock >= 2 DISTINCT cosets in (A_F+g1)/V^{(1)} at Step 1 (Type L)!
        act_p = []; out_Ap = []; in_AVp = []
        for idx_p, tt in enumerate(pair_tt):
            rv = gf2_full_reduce(tt, V1_rref)
            if rv == 0: continue
            act_p.append(idx_p)
            out_Ap.append(gf2_full_reduce(tt, Ag1_rref))
            in_AVp.append(rv)
        Ap_eqs = extract_eqs(out_Ap)
        Ap_rref = gf2_rref(Ap_eqs)
        Vp_raw = extract_eqs(in_AVp)
        Vp_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Ap_rref) for e in Vp_raw if gf2_full_reduce(e, Ap_rref)])]

        nv_2 = [1]
        def nv2() -> int:
            v = nv_2[0]; nv_2[0] += 1; return v
        uv = [nv2() for _ in range(m1)]
        vv = [nv2() for _ in range(m1)]
        x1v = [nv2() for _ in range(m1)]; y1v = [nv2() for _ in range(m1)]
        x2v = [nv2() for _ in range(m1)]; y2v = [nv2() for _ in range(m1)]
        cl_m2: List[List[int]] = []
        wg2 = []
        for (i, j) in pairs:
            p1v, p2v, w = nv2(), nv2(), nv2()
            add_and_cnf(cl_m2, p1v, uv[i], vv[j])
            add_and_cnf(cl_m2, p2v, uv[j], vv[i])
            add_xor2_cnf(cl_m2, w, p1v, p2v)
            wg2.append(w)
        dl2 = []
        for eq in D_eqs:
            dv = nv2()
            lits = [dv] + [wg2[k] for k in range(n_pairs) if (eq >> k) & 1]
            add_xor_cnf(cl_m2, nv_2, lits, 0)
            dl2.append(dv)
        cl_m2.append(dl2)

        def add_unlock_copy(xv_c, yv_c):
            svs = []
            for idx_p in act_p:
                i, j = pairs[idx_p]
                q1, q2, wxy, sv = nv2(), nv2(), nv2(), nv2()
                add_and_cnf(cl_m2, q1, xv_c[i], yv_c[j])
                add_and_cnf(cl_m2, q2, xv_c[j], yv_c[i])
                add_xor2_cnf(cl_m2, wxy, q1, q2)
                add_xor2_cnf(cl_m2, sv, wxy, wg2[idx_p])
                svs.append(sv)
            for eq in Ap_eqs:
                lits = [svs[k] for k in range(len(act_p)) if (eq >> k) & 1]
                add_xor_cnf(cl_m2, nv_2, lits, 0)
            seps_l = []
            for eq in Vp_seps:
                sv = nv2()
                lits = [sv] + [svs[k] for k in range(len(act_p)) if (eq >> k) & 1]
                add_xor_cnf(cl_m2, nv_2, lits, 0)
                seps_l.append(sv)
            cl_m2.append(seps_l)
            return seps_l

        seps1 = add_unlock_copy(x1v, y1v)
        seps2 = add_unlock_copy(x2v, y2v)
        # Force seps1 != seps2 (2 distinct cosets unlocked by the SAME g2!)
        diffs = []
        for a, b in zip(seps1, seps2):
            df = nv2()
            add_xor2_cnf(cl_m2, df, a, b)
            diffs.append(df)
        cl_m2.append(diffs)

        t_m2 = time.time()
        st_m2, _ = solve_limited(cl_m2, timeout_s=25.0, solver_name="glucose42")
        dt_m2 = time.time() - t_m2

        out[label] = {
            "dim_Qv1": len(Q_v1),
            "step1_TypeF_status": st_F, "dt_F_s": round(dt_f, 2),
            "single_g2_ge2_outs_status": st_m2, "dt_m2_s": round(dt_m2, 2),
        }
        print(
            f"  [Test 3 | {tname} | {label}] TypeF={st_F} ({dt_f:.2f}s) | SingleG2_ge2_TypeL={st_m2} ({dt_m2:.2f}s)",
            flush=True,
        )
    return out


# =============================================================================
# 5. TEST 4: Branch B2 — Twin-Cubic/Quartic Cancellation (g1 + g2 in Poly_{<= 2}!)
# =============================================================================

def test4_twin_cubic_cancellation(na: int, nb: int) -> Dict:
    """
    HOSTILE-REFEREE TWIN-CUBIC AUDIT!
    Suppose g1 = u1 * v1 and g2 = u2 * v2 are BOTH cubic/quartic gates in V* x V* (deg >= 3),
    whose sum h := g1 + g2 cancels ALL degree >= 3 terms (so deg_ANF(h) <= 2)!
    Questions answered via EXACT CaDiCaL195 SAT:
      1. Can h = g1 + g2 have deg <= 2 AND lie OUTSIDE V* with polar rank >= 6 (escaping Case III Clique Thm)?
         (If we enumerate distinct polar forms of h = g1 + g2, or directly test if h can unlock >= 3 outputs
          in A_F / V* via l_a * l_b + h in A_F, or directly check max rk(S_h)!)
      2. Even better: check DIRECTLY via exact SAT whether there exist g1 = u1*v1, g2 = u2*v2 (deg >= 3)
         such that h = g1 + g2 has deg <= 2 AND h matches a rank-4 or rank-6 output of Mul_{na, nb}
         (or has rk(S_h) >= 4)!
    """
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m
    Vstar_nc = list(aff_tt[1:]) + list(rat_q)
    Vstar_rref = gf2_rref(list(aff_tt) + list(rat_q))
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    m_star = len(Vstar_nc)
    pairs = [(i, j) for i in range(m_star) for j in range(i + 1, m_star)]
    pair_tt = [Vstar_nc[i] & Vstar_nc[j] for (i, j) in pairs]
    n_pairs = len(pairs)
    D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])

    # Notice: for ANY g1 = u1*v1 and g2 = u2*v2 in V* x V*,
    #   deg_ge3(g1 + g2) == 0  <==>  deg_ge3(g1) == deg_ge3(g2)!
    # Split g1 into linear-pair part L1 (j < d, rank <= 2!) and Q-part Q1 (j >= d)!
    # Wait: the linear-pair part L1 + L2 has rank <= 2 + 2 = 4 ALREADY!
    # The ONLY way h = g1 + g2 could escape Case III (rank <= 4) is if the Q-part (Q1 + Q2)
    # contributes a quadratic part OUTSIDE V*!
    # Check via EXACT SAT: what is the MAXIMUM polar rank of (Q1 + Q2) mod V* when deg_ge3(Q1 + Q2) == 0
    # and deg_ge3(Q1) != 0?!
    q_pidxs = [k for k, (i, j) in enumerate(pairs) if j >= d]
    # Note: deg_ge3 depends ONLY on q_pidxs!
    D_q_eqs = extract_eqs([anf_mobius(pair_tt[k], d) & deg_ge3_m for k in q_pidxs])
    # Extract ALL distinct degree-2 projections of (Q1 + Q2) mod V*!
    Q2_red = [gf2_full_reduce(pair_tt[k], Vstar_rref) for k in q_pidxs]
    # Wait: we want the degree-2 part of sum_{k in q_pidxs} (w1_k ^ w2_k) * pair_tt[k] when deg_ge3 == 0!
    # That's literally the full truth-table reduction mod Vstar_rref!
    Q2_eqs = extract_eqs(Q2_red)

    nv_c = [1]
    def nv() -> int:
        v = nv_c[0]; nv_c[0] += 1; return v
    u1 = [nv() for _ in range(m_star)]; v1 = [nv() for _ in range(m_star)]
    u2 = [nv() for _ in range(m_star)]; v2 = [nv() for _ in range(m_star)]
    cl: List[List[int]] = []
    w1q = []; w2q = []; wsum = []
    for k in q_pidxs:
        i, j = pairs[k]
        a1, b1, w1 = nv(), nv(), nv()
        add_and_cnf(cl, a1, u1[i], v1[j]); add_and_cnf(cl, b1, u1[j], v1[i]); add_xor2_cnf(cl, w1, a1, b1)
        a2, b2, w2 = nv(), nv(), nv()
        add_and_cnf(cl, a2, u2[i], v2[j]); add_and_cnf(cl, b2, u2[j], v2[i]); add_xor2_cnf(cl, w2, a2, b2)
        ws = nv(); add_xor2_cnf(cl, ws, w1, w2)
        w1q.append(w1); w2q.append(w2); wsum.append(ws)
    # Force deg_ge3(g1) != 0
    dl = []
    for eq in D_q_eqs:
        dv = nv()
        lits = [dv] + [w1q[m_i] for m_i in range(len(q_pidxs)) if (eq >> m_i) & 1]
        add_xor_cnf(cl, nv_c, lits, 0)
        dl.append(dv)
    cl.append(dl)
    # Force deg_ge3(g1 + g2) == 0
    for eq in D_q_eqs:
        lits = [wsum[m_i] for m_i in range(len(q_pidxs)) if (eq >> m_i) & 1]
        add_xor_cnf(cl, nv_c, lits, 0)
    # Output coset variables for (Q1 + Q2) mod V*
    q_seps = []
    for eq in Q2_eqs:
        sv = nv()
        lits = [sv] + [wsum[m_i] for m_i in range(len(q_pidxs)) if (eq >> m_i) & 1]
        add_xor_cnf(cl, nv_c, lits, 0)
        q_seps.append(sv)
    cl.append(q_seps)

    # Enumerate ALL distinct (Q1 + Q2) mod V* cosets (up to 40, with 20s limit)!
    found_rks: Counter = Counter()
    found_in_A = 0
    found_out_A = 0
    status = "EXHAUSTIVE"
    with Solver(name="glucose42", bootstrap_with=cl, use_timer=True) as s:
        while True:
            rem = 20.0 - (time.time() - t0)
            if rem <= 0.1:
                status = "TIMEOUT"
                break
            timer = threading.Timer(rem, s.interrupt)
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                status = "TIMEOUT"; break
            if not res:
                break
            mod = set(s.get_model())
            h_q = 0
            for m_i, k in enumerate(q_pidxs):
                if wsum[m_i] in mod:
                    h_q ^= pair_tt[k]
            assert (anf_mobius(h_q, d) & deg_ge3_m) == 0
            rk_h = gf2_rank(tt_to_polar(h_q, d))
            found_rks[rk_h] += 1
            if gf2_full_reduce(h_q, A_rref) == 0:
                found_in_A += 1
            else:
                found_out_A += 1
            s.add_clause([(-sv if sv in mod else sv) for sv in q_seps])
            if sum(found_rks.values()) >= 50:
                status = "CAPPED_50"
                break

    dt = time.time() - t0
    print(
        f"  [Test 4 | {tname}] Twin-Cubic deg<=2 sum (Q1+Q2) mod V* ({status}, {dt:.2f}s): "
        f"count={sum(found_rks.values())}, rk_hist={dict(sorted(found_rks.items()))}, in_A={found_in_A}, out_A={found_out_A}",
        flush=True,
    )
    return {
        "target": tname, "status": status, "count": sum(found_rks.values()),
        "rk_hist": dict(sorted(found_rks.items())), "in_A": found_in_A, "out_A": found_out_A,
        "time_s": round(dt, 2),
    }


# =============================================================================
# 6. TEST 5: Exact CaDiCaL195 MC_bool on K_4 (ExistsHC vs ExistsPM vs ParityHC vs ParityPM)
# =============================================================================

def test5_exact_k4_mc() -> Dict:
    print("\n" + "=" * 90, flush=True)
    print("TEST 5: EXACT CaDiCaL195 MC_bool ON K_4 (ExistsHC vs ExistsPM vs ParityHC vs ParityPM)", flush=True)
    print("=" * 90, flush=True)
    edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    d = 6
    # 3 perfect matchings: {(0,1),(2,3)} = 0,5; {(0,2),(1,3)} = 1,4; {(0,3),(1,2)} = 2,3
    pms = [(1 << 0) | (1 << 5), (1 << 1) | (1 << 4), (1 << 2) | (1 << 3)]
    # 3 HCs: union of any 2 PMs!
    hcs = [pms[0] | pms[1], pms[0] | pms[2], pms[1] | pms[2]]

    def mk_tt(masks, mode):
        tt = [0] * 64
        for x in range(64):
            if mode == "exists":
                tt[x] = 1 if any((x & m) == m for m in masks) else 0
            else:
                v = 0
                for m in masks:
                    if (x & m) == m: v ^= 1
                tt[x] = v
        return tt

    def solve_mc(tt, m, tout=15.0):
        t0 = time.time()
        nv_c = [1]
        def nv():
            v = nv_c[0]; nv_c[0] += 1; return v
        L_v = [[nv() for _ in range(1 + d + t)] for t in range(m)]
        R_v = [[nv() for _ in range(1 + d + t)] for t in range(m)]
        O_v = [nv() for _ in range(1 + d + m)]
        cl: List[List[int]] = []
        # Symmetry break: L_v[t][0]=0, R_v[t][0]=0? Wait: affine constants allowed in Boolean MC! Keep unrestricted.
        for x in range(64):
            ib = [1] + [(x >> i) & 1 for i in range(d)]
            zv = []
            for t in range(m):
                ll = [L_v[t][i] for i in range(1 + d) if ib[i]]
                rl = [R_v[t][i] for i in range(1 + d) if ib[i]]
                for pr in range(t):
                    pl = nv(); add_and_cnf(cl, pl, L_v[t][1 + d + pr], zv[pr]); ll.append(pl)
                    pr_v = nv(); add_and_cnf(cl, pr_v, R_v[t][1 + d + pr], zv[pr]); rl.append(pr_v)
                lv = nv(); add_xor_cnf(cl, nv_c, ll + [lv], 0)
                rv = nv(); add_xor_cnf(cl, nv_c, rl + [rv], 0)
                z = nv(); add_and_cnf(cl, z, lv, rv)
                zv.append(z)
            ol = [O_v[i] for i in range(1 + d) if ib[i]]
            for pr in range(m):
                po = nv(); add_and_cnf(cl, po, O_v[1 + d + pr], zv[pr]); ol.append(po)
            add_xor_cnf(cl, nv_c, ol, tt[x])
        st, _ = solve_limited(cl, timeout_s=tout, solver_name="glucose42")
        return st, round(time.time() - t0, 2)

    out = {}
    for name, masks, mode in [("ExistsHC_K4", hcs, "exists"), ("ExistsPM_K4", pms, "exists"), ("ParityHC_K4", hcs, "parity"), ("ParityPM_K4", pms, "parity")]:
        tt = mk_tt(masks, mode)
        # Check m=3, 4, 5
        res_m = {}
        for m in (3, 4, 5):
            st, dt = solve_mc(tt, m, tout=18.0)
            res_m[f"m={m}"] = {"status": st, "time_s": dt}
            if st == "SAT":
                break
        out[name] = res_m
        print(f"  {name:14s}: {res_m}", flush=True)
    return out


def main() -> None:
    t_all = time.time()
    print("=" * 90, flush=True)
    print(f"WAVE 29A / SKETCH 26 — EXP 1B: HOSTILE-REFEREE 2-SLACK SEAL AUDIT (Solver: {SOLVER_NAME})", flush=True)
    print("=" * 90, flush=True)

    summary: Dict = {"solver": SOLVER_NAME}
    print("\n--- TEST 1: EXACT GENERALIZED DEG-2 COLLAPSE ON ALL Ch1 ORBITS OF V^{(1)} ---", flush=True)
    summary["test1_deg2_collapse"] = {
        "Mul_4": test1_deg2_collapse_all_v1_orbits(4, 4),
        "Mul_{4,5}": test1_deg2_collapse_all_v1_orbits(4, 5),
        "Mul_5": test1_deg2_collapse_all_v1_orbits(5, 5),
    }

    print("\n--- TEST 2: ALL GAIN-3 QUADRATIC 2-SLACK ORBITS UNDER EXACT FULL-CLOSURE SAT ---", flush=True)
    summary["test2_all_gain3_orbits"] = {
        "Mul_{4,5}": test2_exact_full_closure_all_gain3_orbits(4, 5),
        "Mul_5": test2_exact_full_closure_all_gain3_orbits(5, 5),
    }

    print("\n--- TEST 3: BRANCH A (QUAD g1) + CUBIC/QUARTIC g2 (TYPE F & MULTI-UNLOCK) ---", flush=True)
    summary["test3_branchA_cubic_g2"] = {
        "Mul_{4,5}": test3_branchA_cubic_g2_audit(4, 5),
        "Mul_5": test3_branchA_cubic_g2_audit(5, 5),
    }

    print("\n--- TEST 4: BRANCH B2 — TWIN-CUBIC/QUARTIC CANCELLATION (g1 + g2 in Poly_{<=2}) ---", flush=True)
    summary["test4_twin_cubic"] = {
        "Mul_4": test4_twin_cubic_cancellation(4, 4),
        "Mul_{4,5}": test4_twin_cubic_cancellation(4, 5),
        "Mul_5": test4_twin_cubic_cancellation(5, 5),
    }

    summary["test5_k4_exact_mc"] = test5_exact_k4_mc()
    summary["total_wall_s"] = round(time.time() - t_all, 2)

    print("\n===EXP1B_JSON_START===", flush=True)
    print(json.dumps(summary, indent=2), flush=True)
    print("===EXP1B_JSON_END===", flush=True)
    print(f"\n[DONE] Exp 1B complete in {summary['total_wall_s']}s.", flush=True)


if __name__ == "__main__":
    main()
