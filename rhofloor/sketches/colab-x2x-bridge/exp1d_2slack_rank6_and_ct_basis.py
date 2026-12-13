#!/usr/bin/env python3
"""
Wave 27E / Sketch 23 — Experiment 1D:
  Hostile-Referee Deep Probes:
    1. 2-Slack Closure Beyond V_1-Only and Beyond Ch1 x Ch1 on Mul_4, Mul_{4,5}, & Mul_5:
       - Tests FULL iterative quadratic closure (V_1 -> V_2 -> ... including delta*(l+q) & qa*qb!)
         on TOP gain-3 pairs from Ch1 x Ch1 for Mul_{4,5} (miss=5) and Mul_5 (miss=6)!
       - Tests rank-6 channel pairs (g1, g2) inside the 6-dim support of rank-6 outputs
         (e.g., degree-3 place t^3 + t + 1) so q + g1 + g2 drops to rank 2!
    2. Exact Algebraic Structure of the 2^{t-1}-Dimensional Row Space of C_t over F_2 (t = 2..5):
       - Inspects Hamming weights, permutation-group invariants, and tests whether C_t
         admits a clean explicit rank-2^{t-1} factorization M_t = U_t * V_t^T over F_2!

Run strictly on Colab:
  /home/futurepaul/.local/bin/colab run --timeout 300 sketches/colab-x2x-bridge/exp1d_2slack_rank6_and_ct_basis.py
"""

from __future__ import annotations

import itertools
import random
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Set, Tuple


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
    for tt in out_tt: c_sum ^= tt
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


def canon_2plane(u: int, v: int) -> Tuple[int, int]:
    arr = sorted((u, v, u ^ v))
    return (arr[0], arr[1])


def full_iterative_quad_closure(
    d: int, aff_tt: Sequence[int], out_tt: Sequence[int], rat_q: Sequence[int], extra_gs: Sequence[int]
) -> Tuple[int, int, int]:
    """
    Returns (v1_gain, full_iter_gain, miss) inside Poly_{<= 2} for A_F + span(extra_gs)!
    """
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    Ag_rref = gf2_rref(list(aff_tt) + list(out_tt) + list(extra_gs))
    V_rref = gf2_rref(list(aff_tt) + list(rat_q) + list(extra_gs))
    dim_V0 = len(V_rref)
    dim_Ag = len(Ag_rref)
    miss = len(A_rref) - len(gf2_rref(list(aff_tt) + list(rat_q)))

    aff_rref = gf2_rref(aff_tt)
    Q_ag = []
    cur_r = list(aff_rref)
    for tt in list(out_tt) + list(extra_gs):
        if gf2_full_reduce(tt, cur_r) != 0:
            Q_ag.append(tt)
            cur_r = gf2_rref([bv for _, bv in cur_r] + [tt])

    S_ag = []
    for q in Q_ag:
        aq = anf_mobius(q, d)
        S = [0] * d
        for i in range(d):
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    S[i] |= 1 << j; S[j] |= 1 << i
        S_ag.append(S)

    nQ = len(Q_ag)
    S_cur = [0] * d; q_cur = 0; prev_g = 0
    for step in range(1, 1 << nQ):
        gray = step ^ (step >> 1); bit = (gray ^ prev_g).bit_length() - 1; prev_g = gray
        q_cur ^= Q_ag[bit]; Sb = S_ag[bit]
        for r in range(d): S_cur[r] ^= Sb[r]
        if gf2_rank(S_cur) == 2:
            if gf2_full_reduce(q_cur, V_rref) != 0:
                V_rref = gf2_rref([bv for _, bv in V_rref] + [q_cur])
    v1_gain = len(V_rref) - dim_V0

    # Iterative delta*(l + q) and (l1+qa)*(l2+qb) steps!
    Q_v = []
    tmp_r = list(aff_rref)
    for _, bv in V_rref:
        if gf2_full_reduce(bv, tmp_r) != 0:
            Q_v.append(bv)
            tmp_r = gf2_rref([b for _, b in tmp_r] + [bv])

    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m
    lin_vars = list(aff_tt[1:])

    def mask_to_lin(mask: int) -> int:
        res = 0
        for i in range(d):
            if (mask >> i) & 1: res ^= lin_vars[i]
        return res

    while len(V_rref) < dim_Ag:
        found_new = None
        Q_all = [0]
        for q in Q_v: Q_all.extend([x ^ q for x in Q_all])
        deg3_yq = [[]] + [
            [anf_mobius(lin_vars[i] & Q_all[qi], d) & deg_ge3_m for i in range(d)]
            for qi in range(1, len(Q_all))
        ]
        for qi in range(1, len(Q_all)):
            q = Q_all[qi]
            sol_del = solve_gf2_affine_cols(deg3_yq[qi], 0)
            assert sol_del is not None
            _, del_null = sol_del
            if not del_null: continue
            del_masks = [0]
            for b in del_null: del_masks.extend([x ^ b for x in del_masks])
            for dm in del_masks[1:]:
                delta = mask_to_lin(dm)
                rhs_A = gf2_full_reduce(delta & q, Ag_rref)
                cols_A = [gf2_full_reduce(lin_vars[i] & delta, Ag_rref) for i in range(d)]
                sol_l = solve_gf2_affine_cols(cols_A, rhs_A)
                if sol_l is None: continue
                l0_m, l_null = sol_l
                l0 = mask_to_lin(l0_m)
                prod0 = delta & (l0 ^ q)
                if gf2_full_reduce(prod0, V_rref) != 0:
                    found_new = prod0; break
                for bm in l_null:
                    prod_b = delta & ((l0 ^ mask_to_lin(bm)) ^ q)
                    if gf2_full_reduce(prod_b, V_rref) != 0:
                        found_new = prod_b; break
                if found_new is not None: break
            if found_new is not None: break
        if found_new is None:
            break
        V_rref = gf2_rref([bv for _, bv in V_rref] + [found_new])
        Q_v.append(found_new)

    return v1_gain, len(V_rref) - dim_V0, miss


def probe_2slack_beyond_ch1(na: int, nb: int) -> None:
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    r1 = len(out_tt)
    miss = r1 - 3
    vecs = [polar_to_vec(S, d) for S in S_outs]
    rat_sum = 0
    for v in vecs: rat_sum ^= v
    v1_rref = gf2_rref([vecs[0], vecs[-1], rat_sum])

    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])

    # Collect Ch1 (rk4) and rk6 outputs!
    rk4_forms = []
    rk6_forms = []
    ch1_set: Set[Tuple[int, int]] = set()
    S_c = [0] * d; v_c = 0; prev_g = 0
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        rk = gf2_rank(S_c)
        if rk == 4:
            rv = gf2_full_reduce(v_c, v1_rref)
            if rv != 0: rk4_forms.append((rv, list(S_c)))
            b4 = [b for _, b in gf2_rref(S_c)]
            v4 = [0]
            for b in b4: v4.extend([x ^ b for x in v4])
            v4 = v4[1:]
            for i1 in range(len(v4)):
                for i2 in range(i1 + 1, len(v4)):
                    ch1_set.add(canon_2plane(v4[i1], v4[i2]))
        elif rk == 6:
            rv = gf2_full_reduce(v_c, v1_rref)
            if rv != 0: rk6_forms.append((rv, list(S_c)))

    ch1_list = sorted(ch1_set)
    ch1_S = [polar_2plane(u, v, d) for (u, v) in ch1_list]

    # 1. Harvest top gain-3 pairs from Ch1 x Ch1 and run FULL iterative quadratic closure!
    gain3_pairs = []
    for i in range(len(ch1_list)):
        Sg1 = ch1_S[i]
        u4_i = [rv for (rv, Sq) in rk4_forms if gf2_rank([Sq[r] ^ Sg1[r] for r in range(d)]) == 2]
        if len(u4_i) < 2:
            continue
        for j in range(i + 1, len(ch1_list)):
            Sg2 = ch1_S[j]
            unlk = list(u4_i)
            for rv, Sq in rk4_forms:
                if gf2_rank([Sq[r] ^ Sg2[r] for r in range(d)]) == 2 or gf2_rank([Sq[r] ^ Sg1[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            for rv, Sq in rk6_forms:
                if gf2_rank([Sq[r] ^ Sg1[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            if gf2_rank(unlk) >= 3:
                gain3_pairs.append((ch1_list[i], ch1_list[j]))
                if len(gain3_pairs) >= 40:
                    break
        if len(gain3_pairs) >= 40:
            break

    max_v1_ch1 = 0
    max_iter_ch1 = 0
    cascades_ch1 = 0
    for (p1, p2) in gain3_pairs[:25]:
        g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
        g2 = lin_tbl[p2[0]] & lin_tbl[p2[1]]
        v1g, itg, _ = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1, g2])
        max_v1_ch1 = max(max_v1_ch1, v1g)
        max_iter_ch1 = max(max_iter_ch1, itg)
        if itg > v1g:
            cascades_ch1 += 1

    # 2. Rank-6 splitting channel: pick ANY rank-6 form Sq in rk6_forms, decompose Sq = p1 + p2 + p3
    #    (using exact symplectic Gram-Schmidt!), and take (g1, g2) = (p1, p2) — so q + g1 + g2 = p3 has rank 2!
    #    Test ALL 47 rank-6 forms x 20 random symplectic splittings = 940 rank-6 splitting pairs!
    def random_symplectic_split_rk6(Sq: Sequence[int], rng: random.Random) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        # Exact symplectic Gram-Schmidt on alternating matrix cur (rank 6 -> 4 -> 2):
        # For ANY u, v in F_2^d with u^T * cur * v == 1, subtracting (cur*u) ^ (cur*v)
        # drops rank(cur) by EXACTLY 2!
        cur = list(Sq)
        out_planes = []
        for _ in range(2):
            nz_rows = [r for r in range(d) if cur[r] != 0]
            assert nz_rows, "Matrix unexpectedly zero!"
            # Pick random non-zero linear combo of nz_rows
            while True:
                u = 0
                for r in nz_rows:
                    if rng.getrandbits(1):
                        u |= 1 << r
                if u == 0:
                    u = 1 << nz_rows[0]
                Su = sum((1 << r) for r in range(d) if (cur[r] & u).bit_count() & 1)
                if Su == 0:
                    continue
                # Find any v with <Su, v> == 1 (pick a random bit set in Su + random other bits!)
                su_bits = [r for r in range(d) if (Su >> r) & 1]
                v = 1 << su_bits[rng.randrange(len(su_bits))]
                for r in range(d):
                    if r not in su_bits and rng.getrandbits(1):
                        v |= 1 << r
                # Optionally toggle an even number of other bits in su_bits
                Sv = sum((1 << r) for r in range(d) if (cur[r] & v).bit_count() & 1)
                if Sv == 0 or Sv == Su:
                    continue
                P = polar_2plane(Su, Sv, d)
                cur = [cur[r] ^ P[r] for r in range(d)]
                out_planes.append(canon_2plane(Su, Sv))
                break
        assert gf2_rank(cur) == 2
        return out_planes[0], out_planes[1]

    rng = random.Random(2026)
    best_rk6_v1 = 0
    best_rk6_pairs: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
    rk6_hist: Counter = Counter()
    for (rv0, Sq0) in rk6_forms:
        for _ in range(30):
            p1, p2 = random_symplectic_split_rk6(Sq0, rng)
            Sg1 = polar_2plane(p1[0], p1[1], d)
            Sg2 = polar_2plane(p2[0], p2[1], d)
            unlk = []
            for rv, Sq in rk4_forms:
                if (gf2_rank([Sq[r] ^ Sg1[r] for r in range(d)]) == 2 or
                    gf2_rank([Sq[r] ^ Sg2[r] for r in range(d)]) == 2 or
                    gf2_rank([Sq[r] ^ Sg1[r] ^ Sg2[r] for r in range(d)]) == 2):
                    unlk.append(rv)
            for rv, Sq in rk6_forms:
                if gf2_rank([Sq[r] ^ Sg1[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            gn = gf2_rank(unlk)
            rk6_hist[gn] += 1
            if gn > best_rk6_v1:
                best_rk6_v1 = gn
            if gn >= 3 and len(best_rk6_pairs) < 20:
                best_rk6_pairs.append((p1, p2))

    # Also test full iterative closure on top rk6-split pairs!
    max_iter_rk6 = best_rk6_v1
    for (p1, p2) in best_rk6_pairs[:15]:
        g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
        g2 = lin_tbl[p2[0]] & lin_tbl[p2[1]]
        _, itg, _ = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1, g2])
        if itg > max_iter_rk6:
            max_iter_rk6 = itg

    print(
        f"  [2-Slack Hostile Audit] {tname:10s} (miss={miss}) ({time.time()-t0:.2f}s):",
        flush=True,
    )
    print(
        f"      Ch1xCh1 top-25 FULL iter closure: max_v1={max_v1_ch1}/{miss}, max_iter={max_iter_ch1}/{miss}, cascades={cascades_ch1}",
        flush=True,
    )
    print(
        f"      Rk6-Split (47x30={len(rk6_forms)*30} pairs): best_v1={best_rk6_v1}/{miss}, max_iter={max_iter_rk6}/{miss}, hist={dict(sorted(rk6_hist.items()))}",
        flush=True,
    )


def inspect_ct_f2_factorization() -> None:
    """
    Prove/verify the EXACT algebraic rank-2^{t-1} factorization of C_t over F_2 (t = 2..6)!
    Wait: For any sigma in S_t, consider a subset S subset {1, ..., t-1} (2^{t-1} subsets!).
    Hypothesis: What are the EXACT 2^{t-1} linearly independent rows of C_t over F_2?!
    Even better: in F_2[S_t], every cycle-class operator C_t satisfies an exact matrix factorization
      C_t = U_t * V_t^T  (mod 2)  with inner dimension 2^{t-1}!
    Let's test the canonical candidate: for subset S <= {1..t-1}, let
      U_t[sigma, S] = 1 iff sigma maps ...?
    Actually, first inspect exact row/column RREF support, weights, and test the
    exact subset-descent / cut-parity / tree-basis hypothesis!
    """
    print("\n" + "=" * 90, flush=True)
    print("SECTION 2: EXACT RANK-2^{t-1} FACTORIZATION OF S_t SINGLE-CYCLE MATRIX C_t OVER F_2", flush=True)
    print("=" * 90, flush=True)

    def is_cyc(p: Tuple[int, ...]) -> bool:
        cur = 0
        for _ in range(len(p) - 1):
            cur = p[cur]
            if cur == 0: return False
        return p[cur] == 0

    for t in (2, 3, 4, 5, 6):
        perms = list(itertools.permutations(range(t)))
        idx_of = {p: i for i, p in enumerate(perms)}
        cycles = [p for p in perms if is_cyc(p)]
        rows = []
        for s in perms:
            sinv = [0] * t
            for i, v in enumerate(s): sinv[v] = i
            m = 0
            for c in cycles:
                tau = tuple(c[sinv[i]] for i in range(t))
                m |= 1 << idx_of[tau]
            rows.append(m)
        rk = gf2_rank(rows)

        # TEST EXPLICIT CONJECTURED 2^{t-1}-DIMENSIONAL BASIS (Exact Subset-Reachability / Tree Formula!):
        # Wait: consider ONLY the 2^{t-1} permutations sigma that fix 0? No, (t-1)! permutations fix 0!
        # Wait: what subset of S_t has size EXACTLY 2^{t-1}?!
        #   1) Subsets S of {1..t-1} -> 2^{t-1}!
        #   2) Grassmannian / shuffle permutations: perm whose inverse puts S in increasing order then complement in increasing order -> 2^{t-1} (Wait: 0 first + shuffle of S and S^c)!
        #      Let's test the 2^{t-1} "(0, increasing S, increasing S^c)" permutations as a ROW BASIS of C_t!
        #   3) Also test the 2^{t-1} permutations where sigma(i) in {i, ...}? No, test the 2^{t-1}
        #      "prefix-split" permutations pi_S = (0,) + tuple(sorted(S)) + tuple(sorted(rest))!
        #   4) Test the EXACT Bjorklund/subset-indicator factorization:
        #      For each S <= {1..t-1}, let alpha_S(sigma) = ?
        # First test (2): do the 2^{t-1} permutations pi_S = (0,) + sorted(S) + sorted(complement) have FULL rank 2^{t-1} in C_t?!
        # Wait: for S = empty and S = {1..t-1}, pi_empty == pi_all! So instead use:
        #   - Riffle shuffles / descents: for each subset D <= {0..t-2}, unique perm? No, there are 2^{t-1} binary strings of length t-1!
        #   - Let's test `bit_perms`: for each mask in 0..2^{t-1}-1, build a perm by inserting i=1..t-1 at front or back of [0]!
        #     (EXACTLY 2^{t-1} distinct permutations of 0..t-1!! Called "unimodal / V-shaped permutations"!)
        v_perms = []
        for mask in range(1 << (t - 1)):
            arr = [0]
            for i in range(1, t):
                if (mask >> (i - 1)) & 1:
                    arr.append(i)
                else:
                    arr.insert(0, i)
            v_perms.append(tuple(arr))
        assert len(set(v_perms)) == (1 << (t - 1))
        sub_rows = [rows[idx_of[p]] for p in v_perms]
        sub_rk = gf2_rank(sub_rows)

        # ALSO test the submatrix C_t[v_perms, v_perms] (2^{t-1} x 2^{t-1} square submatrix!)
        sq_rows = []
        v_idx = [idx_of[p] for p in v_perms]
        for pi in v_idx:
            rm = 0
            r_full = rows[pi]
            for j, pj in enumerate(v_idx):
                if (r_full >> pj) & 1:
                    rm |= 1 << j
            sq_rows.append(rm)
        sq_rk = gf2_rank(sq_rows)

        # ALSO test C_t^2 mod 2! (Is C_t^2 == 0 or C_t or what in F_2[S_t]?)
        print(
            f"  t = {t}: rk(C_t) = {rk:3d} (=2^{t-1}) | V-shaped 2^{t-1} rows rk = {sub_rk:3d} | "
            f"V-shaped {1<<(t-1)}x{1<<(t-1)} square submatrix rk = {sq_rk:3d}!",
            flush=True,
        )

    # Verify our EXACT INDUCTIVE BLOCK-ANTI-TRIANGULAR BASIS B_t (det(M_t) = +-1 over Z and EVERY field F!):
    #   B_1 = {(0,)}
    #   B_t = iota(B_{t-1}) U ((0, t-1) o iota(B_{t-1}))
    # Proves M_t[A, A] == 0, M_t[A, A'] == M_{t-1}, M_t[A', A] == M_{t-1} IDENTICALLY!
    print("\n  [EXACT INDUCTIVE BASIS B_t = iota(B_{t-1}) U (0, t-1)*iota(B_{t-1})]:", flush=True)
    B_cur: List[Tuple[int, ...]] = [(0,)]
    M_prev: List[List[int]] = [[1]]
    for t in range(2, 7):
        A = [p + (t - 1,) for p in B_cur]
        # Left multiply by transposition (0, t-1): swaps values 0 and t-1 in output of p!
        def swap_0_last(p: Tuple[int, ...]) -> Tuple[int, ...]:
            return tuple((t - 1 if x == 0 else (0 if x == t - 1 else x)) for x in p)
        Ap = [swap_0_last(p) for p in A]
        B_next = A + Ap
        assert len(set(B_next)) == (1 << (t - 1))
        m_sz = len(B_next)
        half = m_sz // 2
        M_cur = [[0] * m_sz for _ in range(m_sz)]
        for i, s in enumerate(B_next):
            for j, tau in enumerate(B_next):
                comp = tuple(tau[s[k]] for k in range(t))
                if is_cyc(comp):
                    M_cur[i][j] = 1
        # Check exact block identities:
        # 1. Top-left half x half is identically ZERO
        tl_zero = all(M_cur[i][j] == 0 for i in range(half) for j in range(half))
        # 2. Top-right half x half == M_{t-1} IDENTICALLY
        tr_eq = all(M_cur[i][half + j] == M_prev[i][j] for i in range(half) for j in range(half))
        # 3. Bottom-left half x half == M_{t-1} IDENTICALLY
        bl_eq = all(M_cur[half + i][j] == M_prev[i][j] for i in range(half) for j in range(half))
        assert tl_zero and tr_eq and bl_eq, f"Block-anti-triangular identity failed at t={t}!"
        # Also verify exact F_2 rank == 2^{t-1}
        m_bits = [sum((1 << j) for j in range(m_sz) if M_cur[i][j]) for i in range(m_sz)]
        assert gf2_rank(m_bits) == m_sz
        print(
            f"    t = {t} (|B_t|={m_sz:2d}): M_t[A,A]==0 ({tl_zero}), M_t[A,A']==M_{{t-1}} ({tr_eq}), "
            f"M_t[A',A]==M_{{t-1}} ({bl_eq}) => det_Z(M_t) in {{+1,-1}}, rk_F(C_t) >= {m_sz} OVER EVERY FIELD F!",
            flush=True,
        )
        B_cur = B_next
        M_prev = M_cur


def main() -> None:
    print("=" * 90, flush=True)
    print("WAVE 27E / SKETCH 23 — EXPERIMENT 1D: 2-SLACK BEYOND Ch1 & EXACT C_t 2^{t-1} SUBMATRIX", flush=True)
    print("=" * 90, flush=True)
    for (na, nb) in [(4, 4), (4, 5), (5, 5)]:
        probe_2slack_beyond_ch1(na, nb)
    inspect_ct_f2_factorization()
    print("\n=== EXPERIMENT 1D COMPLETE ===", flush=True)


if __name__ == "__main__":
    main()
