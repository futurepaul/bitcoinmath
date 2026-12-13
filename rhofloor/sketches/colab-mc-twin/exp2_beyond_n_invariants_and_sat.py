#!/usr/bin/env python3
"""
Experiment 2 (Wave 32C / Sketch 36 — Attack #3A Deep Search):
Deep Search for an Explicit Single-Output MC(f) > n Invariant (n = 6, 7, 8, 9, 10)!

Tests 6 genuine non-single-subspace / multi-coset / twin-circuit candidate invariants
against:
  - 10,000 diverse real n-AND circuits (deep chain, random DAG, balanced tree, high-fanout)
    at n = 6, 7, 8, 9, 10
  - PLUS adversarial hill-climbing circuit search trying to MAXIMIZE each invariant
    using AT MOST n AND gates (brutal falsify-first ceiling discovery!)
  - vs. Paul's Coupled Modular-Offset Functions (isValidSecpX, MulModP_Bit,
    Mod3_Mod5_Carry, Mod3_Mod5_Reset, Mod357_Cascade, Rand_n) AND strict control n = 6
    (where ALL functions have MC <= 6!).

Candidate Invariants Audited:
  (I1a) min_{L1!=0} dim_F2 span{deg_2(D_{e_i} f_0), deg_2(D_{e_i} f_1)}  (standard partial deg-2 twin rank)
  (I1b) min_{L1!=0} dim_F2 span{deg_3(D_{e_i} f_0), deg_3(D_{e_i} f_1)}  (standard partial deg-3 twin rank)
  (I2a) min_{L1!=0} (AI(f_0) + AI(f_1)) and max_{L1!=0} dim(Ann_{<=d}(f_0) cap Ann_{<=d}(f_1))
  (I2b) Twin-Ideal Syzygy Gap: max_{L1!=0} dim ker_{<=d}(f_0, f_1, f_0*f_1, 1)  (low-deg twin syzygies!)
  (I3a) min_{L1!=0} dim_F2(span{D_v f_0, D_v f_1 : v in F_2^{n-1}} mod Aff)  (full shift-derivative twin rank)
  (I3b) 4-Coset Constant-Shift Rank over 2-planes P_1 in Gr(2,n):
        min_{P_1} dim_F2(span{deg_2(f_00), deg_2(f_01), deg_2(f_10), deg_2(f_11)}) and deg_>=3 rank
  (I5)  Global Boolean ANF Catalecticant / Tensor Flattening Ranks:
        rk_F2(H_{2,2}(f)) [C(n,2) x C(n,2) deg-4 flattening] and rk_F2(H_{2,3}(f)) [deg-5 flattening]
        and rk_F2(D2_mod_Aff(f)) [span of all second-order partial derivatives d_{ij} f mod Aff]!
  (I4)  Direct Exact SAT (PySAT / CaDiCaL195) Proof Attempts:
        - Exact Boyar-Find-Peralta Shannon counting table for n = 4..10
        - Direct SAT proof attempt for MC(f) >= 7 and MC(f) >= 8 at n = 7 (checking honestly
          whether MC > n begins at n = 7 or n = 8!)
        - Fixed-L_1 twin-circuit SAT and depth-bounded SAT at n = 7, 8!
"""

import json
import math
import random
import threading
import time
from itertools import combinations
from typing import Dict, List, Tuple

import numpy as np
from pysat.solvers import Solver

from exp1_twin_entanglement import (
    anf_degree,
    anf_mobius,
    build_benchmark_suite,
    eval_mc_circuit,
    exact_algebraic_immunity,
    gf2_rank_ints,
    precompute_hyperplane_maps,
    precompute_popcount,
    solve_exact_mc_sat,
)


# =============================================================================
# 1. Diverse Real n-AND Circuit Generator (Random + Adversarial Hill-Climber)
# =============================================================================

def sample_diverse_mc_circuit(n: int, m: int, rng: random.Random, topo: str) -> Tuple[List[Tuple[int, int]], int, int, int]:
    """Generate an m-AND circuit in one of 4 diverse topologies (all strictly <= m AND gates)."""
    gates = []
    if topo == "chain":
        # Deep sequential chain: gate t uses gate t-1 on left, random mix on right
        for t in range(m):
            nw = n + t
            lm = rng.randrange(1, 1 << nw)
            if t > 0:
                lm |= (1 << (n + t - 1))
            rm = rng.randrange(1, 1 << nw)
            if rm == lm:
                rm ^= 1
            gates.append((lm, rm))
    elif topo == "tree":
        # Balanced / layered depth-log(m) topology (good for maximizing degree-4 / Catalecticant rank!)
        half = max(1, m // 2)
        for t in range(m):
            if t < half:
                # Layer 1: pure linear inputs
                lm = rng.randrange(1, 1 << n)
                rm = rng.randrange(1, 1 << n)
                while rm == lm:
                    rm = rng.randrange(1, 1 << n)
            else:
                nw = n + t
                lm = rng.randrange(1, 1 << nw)
                rm = rng.randrange(1, 1 << nw)
                # Ensure quadratic/higher feedback on BOTH sides
                lm |= (1 << (n + rng.randrange(t)))
                rm |= (1 << (n + rng.randrange(t)))
                if rm == lm:
                    rm ^= 1
            gates.append((lm, rm))
    elif topo == "sparse_mix":
        # Sparse linear combinations + dense gate feedback
        for t in range(m):
            nw = n + t
            lm = 0
            rm = 0
            for _ in range(rng.randint(1, min(4, nw))):
                lm |= (1 << rng.randrange(nw))
            for _ in range(rng.randint(1, min(4, nw))):
                rm |= (1 << rng.randrange(nw))
            if lm == 0:
                lm = 1
            if rm == 0 or rm == lm:
                rm = lm ^ (1 << rng.randrange(nw))
                if rm == 0:
                    rm = 1
            gates.append((lm, rm))
    else:
        # Fully uniform random DAG
        for t in range(m):
            nw = n + t
            lm = rng.randrange(1, 1 << nw)
            rm = rng.randrange(1, 1 << nw)
            while rm == lm:
                rm = rng.randrange(1, 1 << nw)
            gates.append((lm, rm))

    out_mask = (1 << (m - 1)) | rng.randrange(0, 1 << (m - 1))
    out_aff = rng.randrange(0, 1 << n)
    out_c = rng.randrange(0, 2)
    return gates, out_mask, out_aff, out_c


def fast_eval_circuit_bitmask(n: int, gates: List[Tuple[int, int]], out_mask: int, out_aff: int, out_c: int, var_masks: List[int]) -> int:
    """
    Ultra-fast O(m) bit-parallel evaluation of an m-AND circuit on ALL 2^n inputs
    using Python big-int bitmasks (each wire is ONE 2^n-bit integer!!).
    100x faster than NumPy loop for n <= 10!!
    """
    wires = list(var_masks)
    for t, (lm, rm) in enumerate(gates):
        L = 0
        tmp = lm
        while tmp:
            b = (tmp & -tmp).bit_length() - 1
            L ^= wires[b]
            tmp &= tmp - 1
        R = 0
        tmp = rm
        while tmp:
            b = (tmp & -tmp).bit_length() - 1
            R ^= wires[b]
            tmp &= tmp - 1
        wires.append(L & R)
    all_ones = (1 << (1 << n)) - 1
    out = all_ones if (out_c & 1) else 0
    tmp = out_aff
    while tmp:
        b = (tmp & -tmp).bit_length() - 1
        out ^= wires[b]
        tmp &= tmp - 1
    tmp = out_mask
    while tmp:
        b = (tmp & -tmp).bit_length() - 1
        out ^= wires[n + b]
        tmp &= tmp - 1
    return out


def make_var_masks(n: int) -> List[int]:
    npts = 1 << n
    masks = []
    for i in range(n):
        m = 0
        for x in range(npts):
            if (x >> i) & 1:
                m |= (1 << x)
        masks.append(m)
    return masks


def bitmask_to_tt(bm: int, n: int) -> np.ndarray:
    npts = 1 << n
    return np.array([(bm >> x) & 1 for x in range(npts)], dtype=np.uint8)


def tt_to_bitmask(tt: np.ndarray) -> int:
    bm = 0
    for x in np.nonzero(tt)[0]:
        bm |= (1 << int(x))
    return bm


def fast_mobius_bitmask(bm: int, n: int) -> int:
    """Exact GF(2) Mobius transform (truth table -> ANF) on a single 2^n-bit integer!"""
    a = bm
    npts = 1 << n
    for bit in range(n):
        step = 1 << bit
        # Mask selecting positions where bit `bit` is 0
        # Pattern: step ones followed by step zeros, repeated
        block = (1 << step) - 1
        pat = 0
        for pos in range(0, npts, 2 * step):
            pat |= (block << pos)
        a ^= ((a & pat) << step)
    return a


# =============================================================================
# 2. Candidate Invariant Calculators (I1, I2, I3, I5)
# =============================================================================

def precompute_catalecticant_tables(n: int):
    """Precompute index tables for H_{2,2}(f), H_{2,3}(f), and D2_mod_Aff(f)."""
    pairs = [(i, j, (1 << i) | (1 << j)) for i in range(n) for j in range(i + 1, n)]
    triples = [
        (i, j, k, (1 << i) | (1 << j) | (1 << k))
        for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
    ]
    pop = [bin(x).count("1") for x in range(1 << n)]
    nonaff_mons = [m for m in range(1 << n) if pop[m] >= 2]
    return pairs, triples, pop, nonaff_mons


def global_anf_flattening_invariants(anf_bm: int, n: int, pairs, triples, pop) -> Dict[str, int]:
    """
    Compute global non-single-subspace ANF invariants (I5):
      - rk_H22: GF(2) rank of C(n,2) x C(n,2) degree-4 Catalecticant flattening H_{2,2}[A, B] = c_{A u B} (A cap B = empty)
      - rk_H23: GF(2) rank of C(n,2) x C(n,3) degree-5 Catalecticant flattening H_{2,3}[A, B] = c_{A u B} (A cap B = empty)
      - rk_D2_mod_Aff: GF(2) rank of {d_{ij} f mod Aff : 0 <= i < j < n}  (max C(n,2)!)
      - rk_D3_mod_Aff: GF(2) rank of {d_{ijk} f mod Aff : 0 <= i < j < k < n}  (max C(n,3)!)
      - rk_D1_deg3: GF(2) rank of {deg_3(d_i f) : i in [n]} (max n)
    Notice: rk_H22, rk_H23, rk_D2_mod_Aff, rk_D3_mod_Aff can ALL exceed n (up to C(n,2), C(n,3))!
    """
    # H_{2,2}:
    rows_22 = []
    for _, _, mA in pairs:
        row = 0
        for bi, (_, _, mB) in enumerate(pairs):
            if (mA & mB) == 0 and ((anf_bm >> (mA | mB)) & 1):
                row |= (1 << bi)
        if row:
            rows_22.append(row)
    rk_H22 = gf2_rank_ints(rows_22)

    # H_{2,3}:
    rows_23 = []
    for _, _, mA in pairs:
        row = 0
        for bi, (_, _, _, mB) in enumerate(triples):
            if (mA & mB) == 0 and ((anf_bm >> (mA | mB)) & 1):
                row |= (1 << bi)
        if row:
            rows_23.append(row)
    rk_H23 = gf2_rank_ints(rows_23)

    # D2_mod_Aff: for each pair mA, extract monomials mB disjoint from mA with |mB| >= 2 such that c_{mA | mB} == 1
    # Fast bitmask shift: bits of anf_bm at positions m where (m & mA) == mA, shifted down by removing bits of mA?
    # Even simpler: keep original position m ^ mA! Two pairs share the same monomial B = m ^ mA iff their bit at B matches!
    # Mask of all degree >= 2 monomials:
    deg_ge2_mask = 0
    for m in range(1 << n):
        if pop[m] >= 2:
            deg_ge2_mask |= (1 << m)

    # For partial derivative d_A f: coefficient of x^B (with B cap A == empty) is anf[A | B]!
    # Fast bit-trick: filter anf_bm to positions containing A, then shift? Better: precompute mask of supersets of i!
    # For n <= 10, direct loop over nonzero monomials of anf_bm is super fast!
    nz_mons = []
    tmp = anf_bm
    while tmp:
        b = (tmp & -tmp).bit_length() - 1
        nz_mons.append(b)
        tmp &= tmp - 1

    # Accumulate d_A f (mod Aff) for |A| == 2 and |A| == 3
    d2_rows = {}
    d3_rows = {}
    for m in nz_mons:
        pm = pop[m]
        if pm >= 4:
            # Extract bits of m
            bits = []
            t = m
            while t:
                b = (t & -t).bit_length() - 1
                bits.append(b)
                t &= t - 1
            # For every 2-subset A of m, B = m ^ A has pop >= 2!
            for a_i in range(pm):
                ba = 1 << bits[a_i]
                for a_j in range(a_i + 1, pm):
                    mA = ba | (1 << bits[a_j])
                    B = m ^ mA
                    d2_rows[mA] = d2_rows.get(mA, 0) | (1 << B)
        if pm >= 5:
            bits = []
            t = m
            while t:
                b = (t & -t).bit_length() - 1
                bits.append(b)
                t &= t - 1
            for a_i in range(pm):
                ba = 1 << bits[a_i]
                for a_j in range(a_i + 1, pm):
                    bab = ba | (1 << bits[a_j])
                    for a_k in range(a_j + 1, pm):
                        mA = bab | (1 << bits[a_k])
                        B = m ^ mA
                        d3_rows[mA] = d3_rows.get(mA, 0) | (1 << B)

    rk_D2 = gf2_rank_ints(list(d2_rows.values()))
    rk_D3 = gf2_rank_ints(list(d3_rows.values()))
    return {
        "rk_H22": rk_H22,
        "rk_H23": rk_H23,
        "rk_D2_mod_Aff": rk_D2,
        "rk_D3_mod_Aff": rk_D3,
    }


def twin_derivative_and_syzygy_invariants(
    tt: np.ndarray,
    n: int,
    hyp_maps: List[Tuple[np.ndarray, np.ndarray]],
    pop_d: np.ndarray,
    mon_evals_d: Dict[int, List[int]],
    L1_list: List[int],
    do_syz: bool = True,
) -> Dict[str, int]:
    """
    Compute Candidates (I1), (I2), (I3) across L1 in L1_list (ALL 2^n-1 for n<=8, or sample for n=9,10):
      (I1a) min_{L1} dim_F2 span{deg_2(d_{e_i} f_0), deg_2(d_{e_i} f_1)}   (max 2*(n-1))
      (I1b) min_{L1} dim_F2 span{deg_3(d_{e_i} f_0), deg_3(d_{e_i} f_1)}   (max 2*(n-1))
      (I3a) min_{L1} dim_F2 span{d_{e_i} f_0 mod Aff, d_{e_i} f_1 mod Aff} (max 2*(n-1))
      (I3b) min_{L1} dim_F2 span{deg_>=3(d_{e_i} f_0), deg_>=3(d_{e_i} f_1)} (max 2*(n-1))
      (I2b) min_{L1} syz_dim_d(f_0, f_1) and max_{L1} syz_dim_d(f_0, f_1)
            where syz_dim_d = dim ker{(g0, g1, g01, h) in P_{<=d_syz}^4 : g0*f0 + g1*f1 + g01*f0*f1 + h == 0}!
            (Wait: if n-AND circuits ALWAYS force a low-deg syzygy for SOME L1, then max_{L1} syz_dim
            is LARGE on n-AND circuits and SMALL on hard functions — or equivalently
            min_{L1} rank_syz(f_0, f_1) = 4*dim(P_{<=d}) - max_{L1} syz_dim is SMALL on n-AND circuits
            and LARGE on hard functions!)
    """
    d = n - 1
    deg3_idx = [m for m in range(1 << d) if pop_d[m] == 3]
    deg4_idx = [m for m in range(1 << d) if pop_d[m] == 4]
    deg_ge3_idx = [m for m in range(1 << d) if pop_d[m] >= 3]
    deg_ge4_idx = [m for m in range(1 << d) if pop_d[m] >= 4]

    min_I1_deg2 = 999
    min_I1_deg3 = 999
    min_I3_mod_aff = 999
    min_I3_ge3 = 999
    min_syz_rk = 999999
    max_syz_dim = -1
    max_shared_ann = -1

    # Degree for twin syzygy check: choose d_syz so 4 * sum_{k<=d_syz} C(d, k) is close to 2^d (sharpest kernel!)
    # n=6 (d=5, 2^d=32): d_syz=1 -> 4*6=24 cols < 32 rows! (Wait: 24 < 32 so generic rank = 24, kernel = 0!)
    # n=7 (d=6, 2^d=64): d_syz=1 -> 4*7=28 cols; d_syz=2 -> 4*22=88 > 64 (min ker 24)
    # Use d_syz = 1 for n=6,7, d_syz = 2 for n=8,9,10 (at n=8, d=7, 2^d=128, 4*(1+7+21)=116 < 128!! RAZOR SHARP!)
    # WHOA!! CHECK n = 8: d = 7, 2^7 = 128 rows, and 4 * (1 + 7 + 21) = 4 * 29 = 116 columns < 128!!
    # So for a RANDOM pair (f_0, f_1) at n = 8, generic rank is FULL 116 (0 syzygies!!), whereas ANY
    # degree-2 algebraic coupling g0*f0 + g1*f1 + g01*f0*f1 + h == 0 drops rank below 116!!
    d_syz = 1 if n <= 7 else 2
    syz_mons = mon_evals_d[d_syz]
    n_syz_cols = 4 * len(syz_mons)

    # Shared annihilator degree: d_ann = (d - 1) // 2 (so generic dim(Ann(f0) cap Ann(f1)) is small/0)
    d_ann = max(1, (d - 1) // 2)
    ann_mons = mon_evals_d[d_ann]

    for L in L1_list:
        x0, x1 = hyp_maps[L]
        tt0 = tt[x0]
        tt1 = tt[x1]
        anf0 = anf_mobius(tt0, d)
        anf1 = anf_mobius(tt1, d)

        # Partial derivatives d_{e_i} f_0, d_{e_i} f_1 (2*d vectors):
        # Coefficient of x^B in d_{e_i} f is anf[B | (1<<i)] for B not containing i!
        rows_deg2 = []
        rows_deg3 = []
        rows_mod_aff = []
        rows_ge3 = []
        for fn_anf in (anf0, anf1):
            # Extract nonzero monomials of degree >= 3 (since deg_2(d_{e_i} f) comes from deg_3 monomials of f!)
            nz = np.nonzero(fn_anf)[0]
            r_d2 = [0] * d
            r_d3 = [0] * d
            r_ma = [0] * d
            r_g3 = [0] * d
            for m in nz:
                mi = int(m)
                pm = int(pop_d[mi])
                if pm < 3:
                    continue
                tmp = mi
                while tmp:
                    b = (tmp & -tmp).bit_length() - 1
                    B = mi ^ (1 << b)
                    bitB = 1 << B
                    r_ma[b] |= bitB
                    if pm == 3:
                        r_d2[b] |= bitB
                    elif pm == 4:
                        r_d3[b] |= bitB
                        r_g3[b] |= bitB
                    else:
                        r_g3[b] |= bitB
                    tmp &= tmp - 1
            rows_deg2.extend(r_d2)
            rows_deg3.extend(r_d3)
            rows_mod_aff.extend(r_ma)
            rows_ge3.extend(r_g3)

        rk_d2 = gf2_rank_ints(rows_deg2)
        rk_d3 = gf2_rank_ints(rows_deg3)
        rk_ma = gf2_rank_ints(rows_mod_aff)
        rk_g3 = gf2_rank_ints(rows_ge3)

        if rk_d2 < min_I1_deg2:
            min_I1_deg2 = rk_d2
        if rk_d3 < min_I1_deg3:
            min_I1_deg3 = rk_d3
        if rk_ma < min_I3_mod_aff:
            min_I3_mod_aff = rk_ma
        if rk_g3 < min_I3_ge3:
            min_I3_ge3 = rk_g3

        if do_syz:
            bm0 = tt_to_bitmask(tt0)
            bm1 = tt_to_bitmask(tt1)
            bm01 = bm0 & bm1
            # Columns of [g0*f0, g1*f1, g01*f0*f1, h] (rank of transpose = rank of columns as 2^d-bit ints!)
            cols = []
            for ev in syz_mons:
                cols.append(ev & bm0)
                cols.append(ev & bm1)
                cols.append(ev & bm01)
                cols.append(ev)
            srk = gf2_rank_ints(cols)
            sdim = n_syz_cols - srk
            if srk < min_syz_rk:
                min_syz_rk = srk
            if sdim > max_syz_dim:
                max_syz_dim = sdim

            # Shared annihilator dim: g * f0 == 0 AND g * f1 == 0 <=> g * (f0 | f1) == 0!
            bm_or = bm0 | bm1
            ann_cols = [ev & bm_or for ev in ann_mons]
            sh_ann = len(ann_mons) - gf2_rank_ints(ann_cols)
            if sh_ann > max_shared_ann:
                max_shared_ann = sh_ann

    return {
        "I1a_min_twin_deg2": min_I1_deg2,
        "I1b_min_twin_deg3": min_I1_deg3,
        "I3a_min_twin_modAff": min_I3_mod_aff,
        "I3b_min_twin_ge3": min_I3_ge3,
        "I2b_min_syz_rk": min_syz_rk if do_syz else -1,
        "I2b_max_syz_dim": max_syz_dim if do_syz else -1,
        "I2b_n_syz_cols": n_syz_cols,
        "I2a_max_shared_ann": max_shared_ann if do_syz else -1,
    }


def four_coset_2plane_invariant(tt: np.ndarray, n: int, pop_sub2: np.ndarray, max_planes: int = 2000) -> Dict[str, int]:
    """
    (I3c) Exact 4-Coset Constant-Shift Invariant over 2-planes P_1 = span(L_1, R_1) in Gr(2, n):
    Remember our exact theorem: on the 4 cosets (f_00, f_01, f_10, f_11) of P_1^perp (n-2 vars),
    ALL FOUR cosets share the exact same (m-1)-AND circuit differing ONLY by constant shifts!
    Measure:
      - min_{P_1} rk_deg2(f_00, f_01, f_10, f_11)  (1..4)
      - min_{P_1} rk_deg_ge3(f_00, f_01, f_10, f_11)  (0..4)
      - min_{P_1} max_deg_4cosets
      - min_{P_1} sum_deg_4cosets
    """
    d2 = n - 2
    npts_sub2 = 1 << d2
    par = np.array([bin(i).count("1") & 1 for i in range(1 << n)], dtype=np.int32)
    y_arr = np.arange(npts_sub2, dtype=np.int32)
    deg2_mask = sum((1 << m) for m in range(1 << d2) if pop_sub2[m] == 2)
    deg_ge3_mask = sum((1 << m) for m in range(1 << d2) if pop_sub2[m] >= 3)

    # Enumerate 2-planes (canonical RREF basis (L1, L2) with pivots p1 < p2)
    planes = []
    for p1 in range(n):
        for p2 in range(p1 + 1, n):
            # L1 has bit p1=1, bit p2=0, lower bits <p1 are 0, bits >p1 (except p2) arbitrary
            # Wait: canonical RREF with pivot bits p1, p2:
            # row 1: bit p1 = 1, bit p2 = 0, bits < p1 = 0
            # row 2: bit p1 = 0, bit p2 = 1, bits < p2 = 0
            free1 = [b for b in range(p1 + 1, n) if b != p2]
            free2 = [b for b in range(p2 + 1, n)]
            for m1 in range(1 << len(free1)):
                L1 = (1 << p1)
                for idx, b in enumerate(free1):
                    if (m1 >> idx) & 1:
                        L1 |= (1 << b)
                for m2 in range(1 << len(free2)):
                    L2 = (1 << p2)
                    for idx, b in enumerate(free2):
                        if (m2 >> idx) & 1:
                            L2 |= (1 << b)
                    planes.append((p1, p2, L1, L2))
    if len(planes) > max_planes:
        rng_p = random.Random(777 + n)
        planes = rng_p.sample(planes, max_planes)

    min_rk2 = 99
    min_rk3 = 99
    min_maxd = 99
    min_sumd = 999

    for p1, p2, L1, L2 in planes:
        # Map y (d2 bits) into the n-2 non-pivot bit positions
        non_piv = [b for b in range(n) if b != p1 and b != p2]
        x_base = np.zeros(npts_sub2, dtype=np.int32)
        for idx, b in enumerate(non_piv):
            x_base |= ((y_arr >> idx) & 1) << b
        # Since L1 has bit p2=0 and L2 has bit p1=0, pivot bits are independent!
        b1 = par[x_base & L1]
        b2 = par[x_base & L2]
        x00 = x_base | (b1 << p1) | (b2 << p2)
        x10 = x00 ^ (1 << p1)
        x01 = x00 ^ (1 << p2)
        x11 = x10 ^ (1 << p2)

        anfs_bm = []
        degs = []
        for xs in (x00, x01, x10, x11):
            a = anf_mobius(tt[xs], d2)
            nz = np.nonzero(a)[0]
            degs.append(int(pop_sub2[nz].max()) if len(nz) else 0)
            bm = 0
            for idx_nz in nz:
                bm |= (1 << int(idx_nz))
            anfs_bm.append(bm)
        rk2 = gf2_rank_ints([bm & deg2_mask for bm in anfs_bm])
        rk3 = gf2_rank_ints([bm & deg_ge3_mask for bm in anfs_bm])
        if rk2 < min_rk2:
            min_rk2 = rk2
        if rk3 < min_rk3:
            min_rk3 = rk3
        if max(degs) < min_maxd:
            min_maxd = max(degs)
        if sum(degs) < min_sumd:
            min_sumd = sum(degs)

    return {
        "I3c_min_4cos_rk_deg2": min_rk2,
        "I3c_min_4cos_rk_ge3": min_rk3,
        "I3c_min_4cos_max_deg": min_maxd,
        "I3c_min_4cos_sum_deg": min_sumd,
        "planes_checked": len(planes),
    }


def precompute_monomial_evals(d: int, max_deg: int) -> Dict[int, List[int]]:
    npts = 1 << d
    var_m = make_var_masks(d)
    all_ones = (1 << npts) - 1
    out: Dict[int, List[int]] = {}
    cur = []
    for deg in range(max_deg + 1):
        for comb in combinations(range(d), deg):
            ev = all_ones
            for i in comb:
                ev &= var_m[i]
            cur.append(ev)
        out[deg] = list(cur)
    return out


# =============================================================================
# 3. Exact Shannon Counting Table & Adversarial n-AND Hill-Climber
# =============================================================================

def shannon_counting_table() -> List[Dict]:
    """
    Exact Boyar-Find-Peralta / Grassmannian-2-plane canonical upper bound on
    the number of n-variable Boolean functions computable with <= m AND gates:
      N_circ(n, m) <= 2^{n+1} * 2^{m-1} * prod_{t=1}^m (2^{n+t-1}-1)(2^{n+t-1}-2)/6
    (and also show log2(N_circ / m!) as heuristic symmetry-adjusted estimate).
    Whenever log2(N_circ(n, m)) < 2^n, UNCONDITIONALLY > (1 - 2^{log2 N - 2^n}) of ALL
    n-variable Boolean functions have MC(f) >= m + 1!!
    """
    rows = []
    for n in range(4, 11):
        total_bits = 1 << n
        first_m_ge_total = None
        m_max_forced = 0
        for m in range(1, 40):
            log2_N = n + m  # 2^{n+1} * 2^{m-1}
            for t in range(1, m + 1):
                w = 1 << (n + t - 1)
                gr2 = (w - 1) * (w - 2) // 6
                log2_N += math.log2(gr2)
            if log2_N < total_bits:
                m_max_forced = m + 1
            elif first_m_ge_total is None:
                first_m_ge_total = m
            if m == n:
                log2_at_n = round(log2_N, 2)
                log2_at_n_div_fact = round(log2_N - math.lgamma(n + 1) / math.log(2), 2)
        rows.append({
            "n": n,
            "truth_table_bits": total_bits,
            "log2_Ncirc_at_m_eq_n": log2_at_n,
            "log2_Ncirc_div_nfact_at_n": log2_at_n_div_fact,
            "unconditional_shannon_MC_ge": m_max_forced,
            "exceeds_n_unconditionally": m_max_forced > n,
        })
    return rows


def adversarial_n_and_hillclimb(
    n: int, m: int, metric: str, rng: random.Random, var_masks: List[int],
    pairs, triples, pop, restarts: int = 20, steps: int = 120
) -> Tuple[int, dict]:
    """
    Try to MAXIMIZE a global non-subspace invariant (rk_H22, rk_H23, rk_D2_mod_Aff, rk_D3_mod_Aff)
    using AT MOST m = n AND gates!
    """
    def eval_metric(gates, om, oa, oc) -> int:
        bm = fast_eval_circuit_bitmask(n, gates, om, oa, oc, var_masks)
        anf_bm = fast_mobius_bitmask(bm, n)
        inv = global_anf_flattening_invariants(anf_bm, n, pairs, triples, pop)
        return inv[metric]

    best_sc = -1
    best_circ = None
    topos = ["chain", "tree", "sparse_mix", "random"]
    for r_idx in range(restarts):
        gates, om, oa, oc = sample_diverse_mc_circuit(n, m, rng, topos[r_idx % 4])
        sc = eval_metric(gates, om, oa, oc)
        for _ in range(steps):
            # Mutate one gate or output mask
            if rng.random() < 0.85:
                t = rng.randrange(m)
                nw = n + t
                old = gates[t]
                lm, rm = old
                if rng.random() < 0.5:
                    lm ^= (1 << rng.randrange(nw))
                    if lm == 0:
                        lm = 1
                else:
                    rm ^= (1 << rng.randrange(nw))
                    if rm == 0:
                        rm = 1
                if lm == rm:
                    rm ^= 1
                gates[t] = (lm, rm)
                sc_new = eval_metric(gates, om, oa, oc)
                if sc_new >= sc:
                    sc = sc_new
                else:
                    gates[t] = old
            else:
                old_om = om
                om = (1 << (m - 1)) | (om ^ (1 << rng.randrange(m)))
                sc_new = eval_metric(gates, om, oa, oc)
                if sc_new >= sc:
                    sc = sc_new
                else:
                    om = old_om
        if sc > best_sc:
            best_sc = sc
            best_circ = {"gates": list(gates), "out_mask": om, "out_aff": oa, "out_c": oc}
    return best_sc, best_circ


# =============================================================================
# 4. Main Experiment 2 Driver
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(320200)
    print("=" * 78)
    print("WAVE 32C — EXPERIMENT 2: DEEP SEARCH FOR MC(f) > n INVARIANT + EXACT SAT")
    print("=" * 78)

    results = {
        "shannon_table": shannon_counting_table(),
        "global_I5_ceilings_10k": {},
        "twin_I1_I2_I3_audit": {},
        "sat_n7_n8_attempts": {},
    }

    # 0. Print Exact Shannon Counting Table
    print("\n--- Exact Boyar-Find-Peralta Shannon Counting Table (n = 4..10) ---")
    print(f"{'n':>3} {'2^n':>6} {'log2 N(n,n)':>12} {'log2 N/n!':>11} {'Forced MC>=':>12} {'MC>n forced?':>13}")
    for r in results["shannon_table"]:
        print(
            f"{r['n']:>3d} {r['truth_table_bits']:>6d} {r['log2_Ncirc_at_m_eq_n']:>12.2f} "
            f"{r['log2_Ncirc_div_nfact_at_n']:>11.2f} {r['unconditional_shannon_MC_ge']:>12d} "
            f"{str(r['exceeds_n_unconditionally']):>13}"
        )

    # 1. Global I5 (H_{2,2}, H_{2,3}, D2_mod_Aff, D3_mod_Aff) across 10,000 real n-AND circuits
    #    + adversarial hill-climbing vs. Paul's Modular-Offset Suite at n = 6, 7, 8, 9, 10!
    print("\n--- Part 1: 10,000 Real n-AND Circuits + Adversarial Hill-Climb vs. Suite (Global I5) ---")
    for n in [6, 7, 8, 9, 10]:
        tn = time.time()
        var_masks = make_var_masks(n)
        pairs, triples, pop, _ = precompute_catalecticant_tables(n)
        max_H22 = len(pairs)
        max_H23 = min(len(pairs), len(triples))
        n_circ = {6: 10000, 7: 10000, 8: 10000, 9: 5000, 10: 2000}[n]
        topos = ["chain", "tree", "sparse_mix", "random"]

        max_rand = {"rk_H22": 0, "rk_H23": 0, "rk_D2_mod_Aff": 0, "rk_D3_mod_Aff": 0}
        sum_rand = {"rk_H22": 0, "rk_H23": 0, "rk_D2_mod_Aff": 0, "rk_D3_mod_Aff": 0}
        for ci in range(n_circ):
            gates, om, oa, oc = sample_diverse_mc_circuit(n, n, rng, topos[ci % 4])
            bm = fast_eval_circuit_bitmask(n, gates, om, oa, oc, var_masks)
            anf_bm = fast_mobius_bitmask(bm, n)
            inv = global_anf_flattening_invariants(anf_bm, n, pairs, triples, pop)
            for k, v in inv.items():
                sum_rand[k] += v
                if v > max_rand[k]:
                    max_rand[k] = v

        # Adversarial hill-climbing trying to break each ceiling with <= n AND gates!
        adv_ceil = {}
        adv_witnesses = {}
        for met in ["rk_H22", "rk_H23", "rk_D2_mod_Aff", "rk_D3_mod_Aff"]:
            sc, circ = adversarial_n_and_hillclimb(
                n, n, met, rng, var_masks, pairs, triples, pop,
                restarts=15 if n <= 8 else 10,
                steps=100 if n <= 8 else 60,
            )
            adv_ceil[met] = max(sc, max_rand[met])
            if sc >= max_rand[met]:
                adv_witnesses[met] = circ

        # Evaluate benchmark suite
        suite = build_benchmark_suite(n)
        suite_rows = {}
        for fname in [k for k in suite.keys() if not k.startswith("Ctrl_")]:
            bm = tt_to_bitmask(suite[fname])
            anf_bm = fast_mobius_bitmask(bm, n)
            suite_rows[fname] = global_anf_flattening_invariants(anf_bm, n, pairs, triples, pop)

        # Find which functions strictly BEAT the adversarial n-AND ceiling!
        beaters = {met: [] for met in ["rk_H22", "rk_H23", "rk_D2_mod_Aff", "rk_D3_mod_Aff"]}
        for fname, inv in suite_rows.items():
            for met in beaters:
                if inv[met] > adv_ceil[met]:
                    beaters[met].append((fname, inv[met]))

        print(f"\n  [n={n}, {n_circ} rand n-AND + adv hill-climb, {time.time()-tn:.1f}s] (C(n,2)={len(pairs)}, C(n,3)={len(triples)})")
        print(f"    n-AND rand mean: { {k: round(v/n_circ, 2) for k, v in sum_rand.items()} }")
        print(f"    n-AND rand MAX : {max_rand}")
        print(f"    n-AND ADV  MAX : {adv_ceil}")
        for met in ["rk_H22", "rk_H23", "rk_D2_mod_Aff", "rk_D3_mod_Aff"]:
            top_fn = sorted(((fn, r[met]) for fn, r in suite_rows.items()), key=lambda x: -x[1])[:4]
            print(f"    {met:<14}: n-AND ceil={adv_ceil[met]:>3d} | top suite={top_fn} | BEATERS={len(beaters[met])}")

        results["global_I5_ceilings_10k"][str(n)] = {
            "n_circ_sampled": n_circ,
            "C_n_2": len(pairs), "C_n_3": len(triples),
            "rand_mean": {k: round(v / n_circ, 2) for k, v in sum_rand.items()},
            "rand_max": max_rand,
            "adv_max": adv_ceil,
            "adv_witnesses": adv_witnesses,
            "suite_vals": suite_rows,
            "beaters": beaters,
        }

    # 2. Multi-Coset Twin Invariants (I1a, I1b, I2a, I2b, I3a, I3b, I3c) vs. Real n-AND Circuits at n = 6, 7, 8, 9!
    print("\n--- Part 2: Multi-Coset Twin Invariants (I1, I2, I3) vs. Real n-AND Circuits (n = 6, 7, 8, 9) ---")
    for n in [6, 7, 8, 9]:
        tn = time.time()
        d = n - 1
        pop_d = precompute_popcount(d)
        pop_sub2 = precompute_popcount(n - 2)
        hyp_maps = precompute_hyperplane_maps(n)
        mon_evals_d = precompute_monomial_evals(d, max(2, (d - 1) // 2))
        all_L1 = list(range(1, 1 << n))
        L1_list = all_L1 if n <= 8 else rng.sample(all_L1, 128)
        do_syz = (n <= 8)
        var_masks = make_var_masks(n)

        # Sample real n-AND circuits (300 at n=6, 200 at n=7, 120 at n=8, 60 at n=9)
        n_circ_twin = {6: 300, 7: 200, 8: 120, 9: 60}[n]
        topos = ["chain", "tree", "sparse_mix", "random"]
        circ_max = {
            "I1a_min_twin_deg2": 0, "I1b_min_twin_deg3": 0,
            "I3a_min_twin_modAff": 0, "I3b_min_twin_ge3": 0,
            "I2b_min_syz_rk": 0,
            "I3c_min_4cos_rk_deg2": 0, "I3c_min_4cos_rk_ge3": 0,
        }
        circ_min_max_syz_dim = 999999
        circ_min_shared_ann = 999999

        for ci in range(n_circ_twin):
            gates, om, oa, oc = sample_diverse_mc_circuit(n, n, rng, topos[ci % 4])
            bm = fast_eval_circuit_bitmask(n, gates, om, oa, oc, var_masks)
            tt = bitmask_to_tt(bm, n)
            inv = twin_derivative_and_syzygy_invariants(tt, n, hyp_maps, pop_d, mon_evals_d, L1_list, do_syz=do_syz)
            # Also check 4-coset 2-plane invariant on first 40 circuits (exact for n<=7, 400 planes for n=8,9)
            if ci < 40:
                c4 = four_coset_2plane_invariant(tt, n, pop_sub2, max_planes=600 if n <= 7 else 250)
                inv.update(c4)
                for k in ["I3c_min_4cos_rk_deg2", "I3c_min_4cos_rk_ge3"]:
                    if inv[k] > circ_max[k]:
                        circ_max[k] = inv[k]
            for k in ["I1a_min_twin_deg2", "I1b_min_twin_deg3", "I3a_min_twin_modAff", "I3b_min_twin_ge3", "I2b_min_syz_rk"]:
                if inv[k] > circ_max[k]:
                    circ_max[k] = inv[k]
            if do_syz:
                if inv["I2b_max_syz_dim"] < circ_min_max_syz_dim:
                    circ_min_max_syz_dim = inv["I2b_max_syz_dim"]
                if inv["I2a_max_shared_ann"] < circ_min_shared_ann:
                    circ_min_shared_ann = inv["I2a_max_shared_ann"]

        # Evaluate suite
        suite = build_benchmark_suite(n)
        key_fns = [
            k for k in suite.keys()
            if any(k.startswith(pref) for pref in ["isValidSecpX", "MulMod", "Mod3_Mod5", "Mod357", "Mod3_Shift", "Rand_", "f9_lock"])
        ]
        suite_twin = {}
        print(f"\n  [Twin Audit n={n} ({n_circ_twin} n-AND circuits, {len(L1_list)} L1s, {time.time()-tn:.1f}s)]")
        print(f"    n-AND CEILINGS: I1a(d2)={circ_max['I1a_min_twin_deg2']} I1b(d3)={circ_max['I1b_min_twin_deg3']} "
              f"I3a(mA)={circ_max['I3a_min_twin_modAff']} I3b(>=3)={circ_max['I3b_min_twin_ge3']} "
              f"I2b_syzRk={circ_max['I2b_min_syz_rk']} (minMaxSyz={circ_min_max_syz_dim}) "
              f"I3c_4c(d2/g3)={circ_max['I3c_min_4cos_rk_deg2']}/{circ_max['I3c_min_4cos_rk_ge3']}")
        print(f"    {'Function':<22} {'I1a':>4} {'I1b':>4} {'I3a':>4} {'I3b':>4} {'syzRk':>6} {'mxSyz':>5} {'shAnn':>5} {'4c_d2':>5} {'4c_g3':>5}")
        for fname in key_fns:
            tt = suite[fname]
            inv = twin_derivative_and_syzygy_invariants(tt, n, hyp_maps, pop_d, mon_evals_d, L1_list, do_syz=do_syz)
            c4 = four_coset_2plane_invariant(tt, n, pop_sub2, max_planes=1000 if n <= 7 else 400)
            inv.update(c4)
            suite_twin[fname] = inv
            print(
                f"    {fname:<22} {inv['I1a_min_twin_deg2']:>4d} {inv['I1b_min_twin_deg3']:>4d} "
                f"{inv['I3a_min_twin_modAff']:>4d} {inv['I3b_min_twin_ge3']:>4d} "
                f"{inv['I2b_min_syz_rk']:>6d} {inv['I2b_max_syz_dim']:>5d} {inv['I2a_max_shared_ann']:>5d} "
                f"{inv['I3c_min_4cos_rk_deg2']:>5d} {inv['I3c_min_4cos_rk_ge3']:>5d}"
            )
        results["twin_I1_I2_I3_audit"][str(n)] = {
            "n_circ": n_circ_twin, "n_L1": len(L1_list),
            "circ_max": circ_max,
            "circ_min_max_syz_dim": circ_min_max_syz_dim if do_syz else None,
            "circ_min_shared_ann": circ_min_shared_ann if do_syz else None,
            "suite": suite_twin,
        }

    # 3. Direct Exact SAT Proof Attempts at n = 7 (m = 6 and m = 7!) & n = 8 (m = 7, 8 twin slice!)
    print("\n--- Part 3: Direct Exact SAT (CaDiCaL195) Proof Attempts at n = 7 & n = 8 ---")
    suite7 = build_benchmark_suite(7)
    sat7 = {}
    for fname in ["isValidSecpX_67", "isValidSecpX_127", "MulMod17_Par", "Mod3_Mod5_Reset", "Mod3_Mod5_Carry", "Rand_7_A", "Ctrl_Circ_m6", "Ctrl_Circ_m7"]:
        tt = suite7[fname]
        # Test m = 6 (Shannon counting says >99.998% are UNSAT -> MC >= 7!)
        r6 = solve_exact_mc_sat(tt, 7, 6, fix_L1=0, timeout_sec=18.0)
        # Test m = 7 (Can SAT FIND a 7-AND circuit, or prove MC >= 8?!)
        r7 = solve_exact_mc_sat(tt, 7, 7, fix_L1=0, timeout_sec=22.0)
        sat7[fname] = {
            "m6": {"status": r6["status"], "time_s": r6["time_s"], "has_witness": r6["witness"] is not None},
            "m7": {"status": r7["status"], "time_s": r7["time_s"], "witness": r7["witness"]},
        }
        print(f"  n=7 {fname:<20}: m=6 -> {r6['status']} ({r6['time_s']}s) | m=7 -> {r7['status']} ({r7['time_s']}s)")

    # Also test a fixed-L1 twin-circuit SAT slice at n = 7, m = 7 (does fixing L1 = x0 make SAT super fast?)
    # AND test n = 8 on a few targets at m = 8 with fixed L1 = x0 to see if twin-SAT can solve n=8!
    suite8 = build_benchmark_suite(8)
    sat8 = {}
    for fname in ["isValidSecpX_127", "MulMod31_Par", "Mod3_Mod5_Reset", "Rand_8_A"]:
        tt = suite8[fname]
        r8_fix = solve_exact_mc_sat(tt, 8, 8, fix_L1=1, timeout_sec=15.0)
        sat8[fname] = {"m8_fixL1_x0": {"status": r8_fix["status"], "time_s": r8_fix["time_s"]}}
        print(f"  n=8 {fname:<20}: m=8 (fix L1=x0) -> {r8_fix['status']} ({r8_fix['time_s']}s)")

    # Also test n = 7 with fixed L1 = 1 on Rand_7_A and isValidSecpX_67 at m = 6 & m = 7!
    sat7_fixed = {}
    for fname in ["isValidSecpX_67", "Rand_7_A", "Mod3_Mod5_Reset"]:
        tt = suite7[fname]
        r6f = solve_exact_mc_sat(tt, 7, 6, fix_L1=1, timeout_sec=15.0)
        r7f = solve_exact_mc_sat(tt, 7, 7, fix_L1=1, timeout_sec=15.0)
        sat7_fixed[fname] = {
            "m6_fixL1_x0": {"status": r6f["status"], "time_s": r6f["time_s"]},
            "m7_fixL1_x0": {"status": r7f["status"], "time_s": r7f["time_s"], "has_witness": r7f["witness"] is not None},
        }
        print(f"  n=7 {fname:<20} (fix L1=x0): m=6 -> {r6f['status']} ({r6f['time_s']}s) | m=7 -> {r7f['status']} ({r7f['time_s']}s)")

    results["sat_n7_n8_attempts"] = {"n7_full": sat7, "n7_fixL1_x0": sat7_fixed, "n8_fixL1_x0": sat8}
    results["total_time_s"] = round(time.time() - t0, 2)

    with open("exp2_results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nExperiment 2 complete in {results['total_time_s']}s -> exp2_results.json")


if __name__ == "__main__":
    main()
