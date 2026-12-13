#!/usr/bin/env python3
r"""
Wave 31B / Sketch 33 — Experiment 2:
  DIRECT 42-ORBIT CUBIC-g2 CLOSURE + EXACT BRANCH B2 TAXONOMY & FEEDBACK AUDIT ON Mul_5!

  Completely independent of (and cross-checking!) Exp 1's Homomorphism Drop-by-1 theorem:
    2A. ALL 42/42 Ch_1 G-orbits of Mul_5 (closing ALL 40 remaining cubic-g2 orbits from Sketch 26!):
        For EVERY orbit:
          - Step-1 Type F Feedback: (x_0 + g_2)*(c_y + y_0) in (A_F + g_1) \ V^{(1)} (deg(g_2) >= 3)
          - Step-1 Type L: enumerate ALL unlocked outputs Q_2
          - Single-g_2 >= 2 Multi-Unlock check
          - Coupled Step-2 Type L & Type F for EVERY reachable Q_2!
    2B. EXACT Branch B2 Taxonomy on Mul_4, Mul_{4,5}, Mul_5:
        - Enumerate 100% of ALL distinct g_1 (mod V*) in V* x V* (deg(g_1) >= 3) that unlock
          Q_1 = C'(0) = a_0 b_1 + a_1 b_0 via Step-1 Type L!
        - Print exact ANF monomials, degrees, factor structure (verifying 100% have affine factor!),
          and symmetry-orbit count!
        - For EVERY Branch B2 g_1 orbit on Mul_5 (and Mul_{4,5}):
          * Inspect full space V_1 = V* + <g_1, C'(0)> (dim 16 on Mul_5!)
          * Explicitly test Sketch 26's Test 4B TwinCubic + C'(0) witness g_2 = b_0 * C'(0) (and ALL
            deg(g_1 + g_2) <= 2 companions!) under FULL exact closure Cl_{A_2}(V_1 + <g_2>) covering
            ALL 5 Boolean feedback forms: x_0 y_0, (x_0+g_1)y_0, (x_0+g_2)y_0, (x_0+g_1+g_2)y_0,
            AND cross-feedback (x_0 + g_1)(y_0 + g_2)!!
          * Explicitly test Branch B2 Feedback g_2 = (x_2 + g_1) * w_2 (deg up to 5/6) for
            deg(g_2) <= 2 collapse and Step-1 unlocking in A_2!
"""

from __future__ import annotations

import json
import threading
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


def anf_degree(tt: int, d: int) -> int:
    a = anf_mobius(tt, d)
    mx = 0
    while a:
        lsb = a & -a
        m = lsb.bit_length() - 1
        bc = m.bit_count()
        if bc > mx:
            mx = bc
        a ^= lsb
    return mx


def anf_to_str(tt: int, na: int, nb: int, max_terms: int = 12) -> str:
    d = na + nb
    names = [f"a{i}" for i in range(na)] + [f"b{j}" for j in range(nb)]
    a = anf_mobius(tt, d)
    terms = []
    while a:
        lsb = a & -a
        m = lsb.bit_length() - 1
        a ^= lsb
        if m == 0:
            terms.append("1")
        else:
            terms.append("".join(names[i] for i in range(d) if (m >> i) & 1))
    terms.sort(key=lambda s: (-len(s), s))
    if len(terms) > max_terms:
        return " + ".join(terms[:max_terms]) + f" + ... ({len(terms)} terms)"
    return " + ".join(terms) if terms else "0"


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
    for v in vecs: u_bits |= v
    raw = []
    tmp = u_bits
    while tmp:
        lsb = tmp & -tmp
        bit = lsb.bit_length() - 1
        tmp ^= lsb
        eq = 0
        for idx, v in enumerate(vecs):
            if (v >> bit) & 1: eq |= 1 << idx
        if eq: raw.append(eq)
    return [bv for _, bv in gf2_rref(raw)]


def add_xor_cnf(clauses: List[List[int]], next_var: List[int], lits: List[int], rhs: int) -> None:
    if not lits:
        if rhs == 1: clauses.append([])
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


def solve_limited(clauses: List[List[int]], timeout_s: float = 15.0, solver_name: str = "") -> Tuple[str, Optional[Set[int]]]:
    use_solver = solver_name or SOLVER_FAST
    if use_solver == "glucose42":
        with Solver(name="glucose42", bootstrap_with=clauses, use_timer=True) as s:
            timer = threading.Timer(timeout_s, s.interrupt)
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None: return "TIMEOUT", None
            if not res: return "UNSAT", None
            return "SAT", set(s.get_model())
    with Solver(name=use_solver, bootstrap_with=clauses) as s:
        if not s.solve():
            return "UNSAT", None
        return "SAT", set(s.get_model())


# =============================================================================
# PART 2A: ALL 42/42 Ch_1 ORBITS CUBIC/QUARTIC g_2 CLOSURE ON Mul_5!
# =============================================================================

def run_all_42_ch1_orbits_cubic_g2(na: int = 5, nb: int = 5) -> Dict:
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    r1 = len(out_tt)
    miss = r1 - 3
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
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; q_c ^= out_tt[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        if gf2_rank(S_c) == 4:
            rv = gf2_full_reduce(v_c, v1_pol)
            if rv != 0: rk4_forms.append((rv, list(S_c), q_c))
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
        orbits.append((min(orb), len(orb)))

    print(f"\n=== PART 2A: ALL {len(orbits)} Ch_1 ORBITS CUBIC/QUARTIC g_2 AUDIT ON {tname} ===", flush=True)
    aff_rref = gf2_rref(aff_tt)
    records = []
    sealed_cnt = 0

    for oi, (p1, osz) in enumerate(orbits):
        to = time.time()
        g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
        Sg1 = polar_2plane(p1[0], p1[1], d)
        u4 = [(rv, qt) for (rv, Sq, qt) in rk4_forms if gf2_rank([Sq[r] ^ Sg1[r] for r in range(d)]) == 2]
        quad_gain = gf2_rank([rv for rv, _ in u4]) if u4 else 0
        Q_v1 = []
        tmp_r = list(aff_rref)
        for tt in list(rat_q) + [g1] + [qt for _, qt in u4]:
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
        n_pairs = len(pairs)
        D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])

        # (1) Step-1 Type F
        triples = [(a, b, c) for a in range(m1) for b in range(a + 1, m1) for c in range(b + 1, m1)]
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

        nv_f = [1]
        def nvf(): v = nv_f[0]; nv_f[0] += 1; return v
        uv = [nvf() for _ in range(m1)]; vv = [nvf() for _ in range(m1)]
        xv = [nvf() for _ in range(m1)]; yv = [nvf() for _ in range(m1)]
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
        st_F, _ = solve_limited(cl_f, timeout_s=25.0, solver_name=SOLVER_FAST)

        # (2) Step-1 Type L enumeration
        act_p = []; out_Ap = []; in_AVp = []
        for idx_p, tt in enumerate(pair_tt):
            rv = gf2_full_reduce(tt, V1_rref)
            if rv == 0: continue
            act_p.append(idx_p)
            out_Ap.append(gf2_full_reduce(tt, Ag1_rref))
            in_AVp.append(rv)
        Ap_eqs = extract_eqs(out_Ap); Ap_rref = gf2_rref(Ap_eqs)
        Vp_raw = extract_eqs(in_AVp)
        Vp_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Ap_rref) for e in Vp_raw if gf2_full_reduce(e, Ap_rref)])]

        nv_l = [1]
        def nvl(): v = nv_l[0]; nv_l[0] += 1; return v
        uv = [nvl() for _ in range(m1)]; vv = [nvl() for _ in range(m1)]
        xv = [nvl() for _ in range(m1)]; yv = [nvl() for _ in range(m1)]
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

        found_Q2s: List[int] = []
        with Solver(name=SOLVER_FAST, bootstrap_with=cl_l) as s:
            while s.solve() and len(found_Q2s) < 20:
                mod = set(s.get_model())
                ut = vt = xt = yt = 0
                for i in range(m1):
                    if uv[i] in mod: ut ^= V1_nc[i]
                    if vv[i] in mod: vt ^= V1_nc[i]
                    if xv[i] in mod: xt ^= V1_nc[i]
                    if yv[i] in mod: yt ^= V1_nc[i]
                found_Q2s.append((ut & vt) ^ (xt & yt))
                s.add_clause([(-sv if sv in mod else sv) for sv in sl])

        # (3) Single-g2 >=2 Multi-Unlock check
        st_m2 = "UNSAT"
        if len(found_Q2s) >= 2:
            nv_2 = [1]
            def nv2(): v = nv_2[0]; nv_2[0] += 1; return v
            uv = [nv2() for _ in range(m1)]; vv = [nv2() for _ in range(m1)]
            x1v = [nv2() for _ in range(m1)]; y1v = [nv2() for _ in range(m1)]
            x2v = [nv2() for _ in range(m1)]; y2v = [nv2() for _ in range(m1)]
            cl_m2: List[List[int]] = []
            wg2 = []
            for (i, j) in pairs:
                a, b, w = nv2(), nv2(), nv2()
                add_and_cnf(cl_m2, a, uv[i], vv[j]); add_and_cnf(cl_m2, b, uv[j], vv[i]); add_xor2_cnf(cl_m2, w, a, b)
                wg2.append(w)
            dl2 = []
            for eq in D_eqs:
                dv = nv2()
                add_xor_cnf(cl_m2, nv_2, [dv] + [wg2[k] for k in range(n_pairs) if (eq >> k) & 1], 0)
                dl2.append(dv)
            cl_m2.append(dl2)

            def add_copy(xc, yc):
                svs_c = []
                for idx_p in act_p:
                    i, j = pairs[idx_p]
                    a, b, wxy, sv = nv2(), nv2(), nv2(), nv2()
                    add_and_cnf(cl_m2, a, xc[i], yc[j]); add_and_cnf(cl_m2, b, xc[j], yc[i]); add_xor2_cnf(cl_m2, wxy, a, b)
                    add_xor2_cnf(cl_m2, sv, wxy, wg2[idx_p]); svs_c.append(sv)
                for eq in Ap_eqs:
                    add_xor_cnf(cl_m2, nv_2, [svs_c[k] for k in range(len(act_p)) if (eq >> k) & 1], 0)
                seps = []
                for eq in Vp_seps:
                    sv = nv2()
                    add_xor_cnf(cl_m2, nv_2, [sv] + [svs_c[k] for k in range(len(act_p)) if (eq >> k) & 1], 0)
                    seps.append(sv)
                cl_m2.append(seps)
                return seps

            seps1 = add_copy(x1v, y1v); seps2 = add_copy(x2v, y2v)
            diffs = []
            for a, b in zip(seps1, seps2):
                df = nv2(); add_xor2_cnf(cl_m2, df, a, b); diffs.append(df)
            cl_m2.append(diffs)
            st_m2, _ = solve_limited(cl_m2, timeout_s=25.0, solver_name=SOLVER_FAST)

        # (4) Coupled Step-2 Type L & Type F for every reachable Q2
        step2_res = []
        n_ap = len(act_p)
        for qi, Q2_tt in enumerate(found_Q2s):
            V2_nc = V1_nc + [Q2_tt]
            V2_rref = gf2_rref(list(aff_tt) + Q_v1 + [Q2_tt])
            m2 = len(V2_nc)
            pairs2 = [(i, j) for i in range(m2) for j in range(i + 1, m2)]
            tt_p2 = [V2_nc[i] & V2_nc[j] for (i, j) in pairs2]
            Q2_red = gf2_full_reduce(Q2_tt, V1_rref)
            Q2_match_eqs = extract_eqs(in_AVp + [Q2_red])

            # Step-2 Type L
            act2 = []; out2 = []; in2 = []
            for idx_p, tt in enumerate(tt_p2):
                rv = gf2_full_reduce(tt, V2_rref)
                if rv == 0: continue
                act2.append(idx_p); out2.append(gf2_full_reduce(tt, Ag1_rref)); in2.append(rv)
            A2_eqs = extract_eqs(out2); A2_rref = gf2_rref(A2_eqs)
            V2_raw = extract_eqs(in2)
            V2_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, A2_rref) for e in V2_raw if gf2_full_reduce(e, A2_rref)])]

            st_2L = "UNSAT"
            if V2_seps:
                nv2l = [1]
                def n2l(): v = nv2l[0]; nv2l[0] += 1; return v
                u1 = [n2l() for _ in range(m1)]; v1 = [n2l() for _ in range(m1)]
                x1 = [n2l() for _ in range(m1)]; y1 = [n2l() for _ in range(m1)]
                cl2: List[List[int]] = []
                wg0 = []
                for (i, j) in pairs:
                    a, b, w = n2l(), n2l(), n2l()
                    add_and_cnf(cl2, a, u1[i], v1[j]); add_and_cnf(cl2, b, u1[j], v1[i]); add_xor2_cnf(cl2, w, a, b)
                    wg0.append(w)
                dl2 = []
                for eq in D_eqs:
                    dv = n2l()
                    add_xor_cnf(cl2, nv2l, [dv] + [wg0[k] for k in range(n_pairs) if (eq >> k) & 1], 0)
                    dl2.append(dv)
                cl2.append(dl2)
                s1v = []
                for idx_p in act_p:
                    i, j = pairs[idx_p]
                    a, b, wxy, sv = n2l(), n2l(), n2l(), n2l()
                    add_and_cnf(cl2, a, x1[i], y1[j]); add_and_cnf(cl2, b, x1[j], y1[i]); add_xor2_cnf(cl2, wxy, a, b)
                    add_xor2_cnf(cl2, sv, wxy, wg0[idx_p]); s1v.append(sv)
                for eq in Q2_match_eqs:
                    add_xor_cnf(cl2, nv2l, [s1v[k] for k in range(n_ap) if (eq >> k) & 1], (eq >> n_ap) & 1)

                x2 = [n2l() for _ in range(m2)]; y2 = [n2l() for _ in range(m2)]; c2 = n2l()
                s2v = []
                for idx_p in act2:
                    i, j = pairs2[idx_p]
                    a, b, wxy = n2l(), n2l(), n2l()
                    add_and_cnf(cl2, a, x2[i], y2[j]); add_and_cnf(cl2, b, x2[j], y2[i]); add_xor2_cnf(cl2, wxy, a, b)
                    if j < m1:
                        cg, sv = n2l(), n2l()
                        add_and_cnf(cl2, cg, c2, wg0[p_idx[(i, j)]]); add_xor2_cnf(cl2, sv, wxy, cg)
                        s2v.append(sv)
                    else:
                        s2v.append(wxy)
                for eq in A2_eqs:
                    add_xor_cnf(cl2, nv2l, [s2v[k] for k in range(len(act2)) if (eq >> k) & 1], 0)
                sl2 = []
                for eq in V2_seps:
                    sv = n2l()
                    add_xor_cnf(cl2, nv2l, [sv] + [s2v[k] for k in range(len(act2)) if (eq >> k) & 1], 0)
                    sl2.append(sv)
                cl2.append(sl2)
                st_2L, _ = solve_limited(cl2, timeout_s=20.0, solver_name=SOLVER_FAST)

            # Step-2 Type F
            triples2 = [(a, b, c) for a in range(m2) for b in range(a + 1, m2) for c in range(b + 1, m2)]
            n_p2 = len(pairs2)
            all_t2 = list(tt_p2) + [V2_nc[a] & V2_nc[b] & V2_nc[c] for (a, b, c) in triples2]
            act_f2 = []; out_Af2 = []; in_AVf2 = []
            for idx_t, tt in enumerate(all_t2):
                rv = gf2_full_reduce(tt, V2_rref)
                if rv == 0: continue
                act_f2.append(idx_t); out_Af2.append(gf2_full_reduce(tt, Ag1_rref)); in_AVf2.append(rv)
            Af2_eqs = extract_eqs(out_Af2); Af2_rref = gf2_rref(Af2_eqs)
            Vf2_raw = extract_eqs(in_AVf2)
            Vf2_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Af2_rref) for e in Vf2_raw if gf2_full_reduce(e, Af2_rref)])]

            st_2F = "UNSAT"
            if Vf2_seps:
                nv2f = [1]
                def n2f(): v = nv2f[0]; nv2f[0] += 1; return v
                u1 = [n2f() for _ in range(m1)]; v1 = [n2f() for _ in range(m1)]
                x1 = [n2f() for _ in range(m1)]; y1 = [n2f() for _ in range(m1)]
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
                s1v = []
                for idx_p in act_p:
                    i, j = pairs[idx_p]
                    a, b, wxy, sv = n2f(), n2f(), n2f(), n2f()
                    add_and_cnf(cl2f, a, x1[i], y1[j]); add_and_cnf(cl2f, b, x1[j], y1[i]); add_xor2_cnf(cl2f, wxy, a, b)
                    add_xor2_cnf(cl2f, sv, wxy, wg0[idx_p]); s1v.append(sv)
                for eq in Q2_match_eqs:
                    add_xor_cnf(cl2f, nv2f, [s1v[k] for k in range(n_ap) if (eq >> k) & 1], (eq >> n_ap) & 1)

                x2 = [n2f() for _ in range(m2)]; y2 = [n2f() for _ in range(m2)]; cy2 = n2f()
                tvars2 = []
                for idx_t in act_f2:
                    if idx_t < n_p2:
                        i, j = pairs2[idx_t]
                        q1v, q2v, wxy = n2f(), n2f(), n2f()
                        add_and_cnf(cl2f, q1v, x2[i], y2[j]); add_and_cnf(cl2f, q2v, x2[j], y2[i]); add_xor2_cnf(cl2f, wxy, q1v, q2v)
                        if j < m1:
                            yy, yyc, wy, tv = n2f(), n2f(), n2f(), n2f()
                            add_xor2_cnf(cl2f, yy, y2[i], y2[j]); add_xor2_cnf(cl2f, yyc, yy, cy2)
                            add_and_cnf(cl2f, wy, wg0[p_idx[(i, j)]], yyc); add_xor2_cnf(cl2f, tv, wxy, wy)
                            tvars2.append(tv)
                        else:
                            tvars2.append(wxy)
                    else:
                        a, b, c = triples2[idx_t - n_p2]
                        terms = []
                        if b < m1:
                            t1 = n2f(); add_and_cnf(cl2f, t1, wg0[p_idx[(a, b)]], y2[c]); terms.append(t1)
                        if c < m1:
                            t2 = n2f(); add_and_cnf(cl2f, t2, wg0[p_idx[(a, c)]], y2[b]); terms.append(t2)
                            t3 = n2f(); add_and_cnf(cl2f, t3, wg0[p_idx[(b, c)]], y2[a]); terms.append(t3)
                        if not terms:
                            z0 = n2f(); cl2f.append([-z0]); tvars2.append(z0)
                        elif len(terms) == 1:
                            tvars2.append(terms[0])
                        else:
                            tv = n2f(); add_xor_cnf(cl2f, nv2f, terms + [tv], 0); tvars2.append(tv)
                for eq in Af2_eqs:
                    add_xor_cnf(cl2f, nv2f, [tvars2[k] for k in range(len(act_f2)) if (eq >> k) & 1], 0)
                slf2 = []
                for eq in Vf2_seps:
                    sv = n2f()
                    add_xor_cnf(cl2f, nv2f, [sv] + [tvars2[k] for k in range(len(act_f2)) if (eq >> k) & 1], 0)
                    slf2.append(sv)
                cl2f.append(slf2)
                # On m2 >= 17 (dim_Qv1 >= 6) use interrupt-safe glucose42 with 12s cap to prevent hang
                if m2 >= 17:
                    st_2F, _ = solve_limited(cl2f, timeout_s=12.0, solver_name="glucose42")
                else:
                    st_2F, _ = solve_limited(cl2f, timeout_s=20.0, solver_name=SOLVER_FAST)

            step2_res.append({"Q2_rk": gf2_rank(tt_to_polar(Q2_tt, d)), "L": st_2L, "F": st_2F})

        all_s2_unsat = all(r["L"] == "UNSAT" and r["F"] == "UNSAT" for r in step2_res)
        max_tot_gain = quad_gain + (1 if found_Q2s else 0)
        is_sealed = (st_F == "UNSAT") and (st_m2 == "UNSAT") and all_s2_unsat and (max_tot_gain < miss)
        if is_sealed:
            sealed_cnt += 1
        rec = {
            "orb": oi + 1, "plane": [hex(p1[0]), hex(p1[1])], "osz": osz,
            "quad_gain": quad_gain, "dim_Qv1": len(Q_v1),
            "TypeF": st_F, "num_Q2": len(found_Q2s), "MultiQ2": st_m2,
            "step2": step2_res, "max_tot_gain": max_tot_gain, "sealed": is_sealed,
            "dt_s": round(time.time() - to, 2),
        }
        records.append(rec)
        print(
            f"  [Orb {oi+1:2d}/{len(orbits)}] plane=({hex(p1[0])},{hex(p1[1])}) osz={osz:2d} qgn={quad_gain} "
            f"| TypeF={st_F} #Q2={len(found_Q2s)} m2={st_m2} s2={[(r['L'],r['F']) for r in step2_res]} "
            f"| max_gn={max_tot_gain}/{miss} sealed={is_sealed} [{rec['dt_s']}s]",
            flush=True,
        )

    dt = round(time.time() - t0, 2)
    print(f"  [DONE PART 2A | {tname}] {sealed_cnt}/{len(orbits)} Ch_1 orbits DIRECTLY SEALED in {dt}s!", flush=True)
    return {"target": tname, "n_orbits": len(orbits), "sealed": sealed_cnt, "time_s": dt, "records": records}


# =============================================================================
# PART 2B: EXACT BRANCH B2 TAXONOMY & FULL 5-FORM FEEDBACK AUDIT!
# =============================================================================

def run_branchB2_exact_taxonomy(na: int, nb: int) -> Dict:
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    r1 = len(out_tt)
    miss = r1 - 3
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m

    Q1_tt = out_tt[1]  # C'(0) = a_0 b_1 + a_1 b_0
    Vstar_nc = list(aff_tt[1:]) + list(rat_q)
    Vstar_rref = gf2_rref(list(aff_tt) + list(rat_q))
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    m_star = len(Vstar_nc)
    pairs = [(i, j) for i in range(m_star) for j in range(i + 1, m_star)]
    pair_tt = [Vstar_nc[i] & Vstar_nc[j] for (i, j) in pairs]
    n_pairs = len(pairs)
    D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])

    act_p = []; in_AVp = []
    for idx_p, tt in enumerate(pair_tt):
        rv = gf2_full_reduce(tt, Vstar_rref)
        if rv == 0: continue
        act_p.append(idx_p); in_AVp.append(rv)
    Q1_red = gf2_full_reduce(Q1_tt, Vstar_rref)
    Q1_match_eqs = extract_eqs(in_AVp + [Q1_red])
    n_ap = len(act_p)

    # Also extract separating equations for g_1 mod V* (to enumerate ALL distinct cosets of g_1 mod V*!)
    G1_seps = extract_eqs(in_AVp)

    nv_c = [1]
    def nv(): v = nv_c[0]; nv_c[0] += 1; return v
    u1 = [nv() for _ in range(m_star)]; v1 = [nv() for _ in range(m_star)]
    x1 = [nv() for _ in range(m_star)]; y1 = [nv() for _ in range(m_star)]
    cl: List[List[int]] = []
    wg = []
    for (i, j) in pairs:
        a, b, w = nv(), nv(), nv()
        add_and_cnf(cl, a, u1[i], v1[j]); add_and_cnf(cl, b, u1[j], v1[i]); add_xor2_cnf(cl, w, a, b)
        wg.append(w)
    dl = []
    for eq in D_eqs:
        dv = nv()
        add_xor_cnf(cl, nv_c, [dv] + [wg[k] for k in range(n_pairs) if (eq >> k) & 1], 0)
        dl.append(dv)
    cl.append(dl)
    s1v = []
    for idx_p in act_p:
        i, j = pairs[idx_p]
        a, b, wxy, sv = nv(), nv(), nv(), nv()
        add_and_cnf(cl, a, x1[i], y1[j]); add_and_cnf(cl, b, x1[j], y1[i]); add_xor2_cnf(cl, wxy, a, b)
        add_xor2_cnf(cl, sv, wxy, wg[idx_p]); s1v.append(sv)
    for eq in Q1_match_eqs:
        add_xor_cnf(cl, nv_c, [s1v[k] for k in range(n_ap) if (eq >> k) & 1], (eq >> n_ap) & 1)
    g1_coord = []
    for eq in G1_seps:
        gv = nv()
        add_xor_cnf(cl, nv_c, [gv] + [wg[act_p[k]] for k in range(n_ap) if (eq >> k) & 1], 0)
        g1_coord.append(gv)

    b2_g1s = []
    with Solver(name=SOLVER_FAST, bootstrap_with=cl) as s:
        while s.solve() and len(b2_g1s) < 200:
            mod = set(s.get_model())
            ut = vt = xt = yt = 0
            u_q = 0; v_q = 0
            for i in range(m_star):
                if u1[i] in mod:
                    ut ^= Vstar_nc[i]
                    if i >= d: u_q |= 1 << (i - d)
                if v1[i] in mod:
                    vt ^= Vstar_nc[i]
                    if i >= d: v_q |= 1 << (i - d)
                if x1[i] in mod: xt ^= Vstar_nc[i]
                if y1[i] in mod: yt ^= Vstar_nc[i]
            g1_tt = ut & vt
            has_affine_factor = (u_q == 0) or (v_q == 0) or (u_q == v_q)
            b2_g1s.append({
                "g1_tt": g1_tt,
                "deg": anf_degree(g1_tt, d),
                "u_q": u_q, "v_q": v_q,
                "has_affine_factor": has_affine_factor,
                "u_str": anf_to_str(ut, na, nb, 6),
                "v_str": anf_to_str(vt, na, nb, 6),
                "g1_str": anf_to_str(g1_tt, na, nb, 8),
            })
            s.add_clause([(-gv if gv in mod else gv) for gv in g1_coord])

    exhausted = len(b2_g1s) < 200
    all_affine = all(x["has_affine_factor"] for x in b2_g1s)
    deg_hist = dict(Counter(x["deg"] for x in b2_g1s))
    print(
        f"\n=== PART 2B | {tname} BRANCH B2 EXACT g_1 ENUMERATION ==="
        f"\n  total distinct g_1 mod V* = {len(b2_g1s)} (exhausted={exhausted}), deg_hist={deg_hist}, ALL_have_affine_factor={all_affine}",
        flush=True,
    )
    for idx, rec in enumerate(b2_g1s[:8]):
        print(f"    g1#{idx+1}: deg={rec['deg']} u=({rec['u_str']}) * v=({rec['v_str']}) | g1={rec['g1_str']}", flush=True)

    # Now audit FULL exact closure of Test 4B's TwinCubic + C'(0) witness AND feedback g_2 on g1#1!
    full_closure_tests = []
    if b2_g1s and na == 5 and nb == 5:
        # Test exact full 5-form Boolean closure Cl_{A_2}(V_1 + <g_2>) on explicit witnesses:
        #   Witness 1: g_1 = b_1 * C(0) = a_0 b_0 b_1 (or first b2_g1s!), g_2 = b_0 * C'(0) = a_0 b_0 b_1 + a_1 b_0!
        #   (Notice: g_1 + g_2 = a_1 b_0 has deg 2, rk 2!)
        #   Witness 2: g_1 = b2_g1s[0]["g1_tt"], g_2 = b_0 * C'(0)
        #   Witness 3: g_1 = b2_g1s[0]["g1_tt"], g_2 = a_0 * C'(0)
        #   Witness 4: Feedback g_2 = g_1 * a_2 (deg 4!)
        #   Witness 5: Feedback g_2 = (g_1 + b_2) * (a_2 + C'(0)) (deg 5!)
        def exact_full_closure_dim_A0(g1_tt: int, g2_tt: int, label: str) -> Dict:
            """
            Compute EXACT full multiplicative closure V_2 = Cl_{A_2}(V^* + <C'(0), g_1, g_2>)
            inside A_2 = A_0 + <g_1, g_2> using exact SAT on ALL pairs in V_2 x V_2
            (automatically covers ALL 5 Boolean feedback forms including (x+g_1)(y+g_2)!!).
            """
            t_c = time.time()
            A2_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g1_tt, g2_tt])
            Q_cur = []
            V_rref = gf2_rref(aff_tt)
            for tt in list(rat_q) + [Q1_tt, g1_tt, g2_tt]:
                if gf2_full_reduce(tt, V_rref) != 0:
                    Q_cur.append(tt)
                    V_rref = gf2_rref([bv for _, bv in V_rref] + [tt])
            steps = 0
            while True:
                V_nc = list(aff_tt[1:]) + Q_cur
                mv = len(V_nc)
                ps = [(i, j) for i in range(mv) for j in range(i + 1, mv)]
                act = []; out_a = []; in_av = []
                for idx_p, (i, j) in enumerate(ps):
                    tt = V_nc[i] & V_nc[j]
                    rv = gf2_full_reduce(tt, V_rref)
                    if rv == 0: continue
                    act.append(idx_p)
                    out_a.append(gf2_full_reduce(tt, A2_rref))
                    in_av.append(rv)
                Aeq = extract_eqs(out_a); Ar = gf2_rref(Aeq)
                Vraw = extract_eqs(in_av)
                Vsep = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Ar) for e in Vraw if gf2_full_reduce(e, Ar)])]
                if not Vsep:
                    break
                nvc = [1]
                def n_(): v = nvc[0]; nvc[0] += 1; return v
                uv = [n_() for _ in range(mv)]; vv = [n_() for _ in range(mv)]
                clx: List[List[int]] = []
                wx = []
                for idx_p in act:
                    i, j = ps[idx_p]
                    a, b, w = n_(), n_(), n_()
                    add_and_cnf(clx, a, uv[i], vv[j]); add_and_cnf(clx, b, uv[j], vv[i]); add_xor2_cnf(clx, w, a, b)
                    wx.append(w)
                for eq in Aeq:
                    add_xor_cnf(clx, nvc, [wx[k] for k in range(len(act)) if (eq >> k) & 1], 0)
                slx = []
                for eq in Vsep:
                    sv = n_()
                    add_xor_cnf(clx, nvc, [sv] + [wx[k] for k in range(len(act)) if (eq >> k) & 1], 0)
                    slx.append(sv)
                clx.append(slx)
                with Solver(name=SOLVER_FAST, bootstrap_with=clx) as s:
                    if not s.solve():
                        break
                    mod = set(s.get_model())
                    ut = vt = 0
                    for i in range(mv):
                        if uv[i] in mod: ut ^= V_nc[i]
                        if vv[i] in mod: vt ^= V_nc[i]
                    prod = ut & vt
                    Q_cur.append(prod)
                    V_rref = gf2_rref([bv for _, bv in V_rref] + [prod])
                    steps += 1
            # Compute dim((V_2 \cap A_0) / V*) = dim(V_2) + dim(A_0) - dim(V_2 + A_0) - dim(V*)
            dim_V2 = len(V_rref)
            dim_A0 = len(A_rref)
            dim_sum = len(gf2_rref([bv for _, bv in V_rref] + [bv for _, bv in A_rref]))
            dim_inter = dim_V2 + dim_A0 - dim_sum
            gain_A0 = dim_inter - len(Vstar_rref)
            out_d = {
                "label": label, "deg_g1": anf_degree(g1_tt, d), "deg_g2": anf_degree(g2_tt, d),
                "deg_g1_plus_g2": anf_degree(g1_tt ^ g2_tt, d),
                "closure_steps": steps, "gain_in_A0": gain_A0, "miss": miss,
                "full_unlock": gain_A0 >= miss, "dt_s": round(time.time() - t_c, 2),
            }
            print(f"    [Full-5Form Closure | {label}] deg=({out_d['deg_g1']},{out_d['deg_g2']},sum={out_d['deg_g1_plus_g2']}) steps={steps} gain={gain_A0}/{miss} FULL={out_d['full_unlock']} [{out_d['dt_s']}s]", flush=True)
            return out_d

        g1_0 = b2_g1s[0]["g1_tt"]
        b0 = aff_tt[1 + na]; b1 = aff_tt[1 + na + 1]; a0 = aff_tt[1]; a2 = aff_tt[3]; b2 = aff_tt[1 + na + 2]
        full_closure_tests.append(exact_full_closure_dim_A0(b1 & rat_q[0], b0 & Q1_tt, "Test4B_b1C0_b0C'0"))
        full_closure_tests.append(exact_full_closure_dim_A0(g1_0, b0 & Q1_tt, "B2_g1#1_with_b0C'0"))
        full_closure_tests.append(exact_full_closure_dim_A0(g1_0, a0 & Q1_tt, "B2_g1#1_with_a0C'0"))
        full_closure_tests.append(exact_full_closure_dim_A0(g1_0, g1_0 & a2, "B2_Feedback_g1*a2_deg4"))
        full_closure_tests.append(exact_full_closure_dim_A0(g1_0, (g1_0 ^ b2) & (a2 ^ Q1_tt), "B2_Feedback_deg5"))

    dt = round(time.time() - t0, 2)
    return {
        "target": tname,
        "num_b2_g1": len(b2_g1s),
        "exhausted": exhausted,
        "deg_hist": deg_hist,
        "all_have_affine_factor": all_affine,
        "sample_g1s": [{k: v for k, v in r.items() if k != "g1_tt"} for r in b2_g1s[:12]],
        "full_closure_tests": full_closure_tests,
        "time_s": dt,
    }


def main() -> None:
    t_all = time.time()
    print("=" * 92, flush=True)
    print(f"WAVE 31B / SKETCH 33 — EXP 2: DIRECT 42-ORBIT CUBIC-g2 & BRANCH B2 AUDIT ({SOLVER_FAST})", flush=True)
    print("=" * 92, flush=True)

    out = {
        "solver_fast": SOLVER_FAST,
        "part2B_branchB2": {
            "Mul_4": run_branchB2_exact_taxonomy(4, 4),
            "Mul_{4,5}": run_branchB2_exact_taxonomy(4, 5),
            "Mul_5": run_branchB2_exact_taxonomy(5, 5),
        },
        "part2A_all42_ch1_mul5": run_all_42_ch1_orbits_cubic_g2(5, 5),
    }
    out["total_wall_s"] = round(time.time() - t_all, 2)

    with open("/tmp/exp2_direct_results.json", "w") as f:
        json.dump(out, f, indent=2)

    print("\n===EXP2_SUMMARY_START===", flush=True)
    print(json.dumps(out, indent=2), flush=True)
    print("===EXP2_SUMMARY_END===", flush=True)
    print(f"\n[DONE] Exp 2 complete in {out['total_wall_s']}s.", flush=True)


if __name__ == "__main__":
    main()
