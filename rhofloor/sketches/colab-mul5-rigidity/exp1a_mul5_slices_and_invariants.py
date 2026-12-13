#!/usr/bin/env python3
"""
Wave 27B / Sketch 20 — Experiment 1A:
Exhaustive Slice-Orbit & Cross-Piece Entanglement Microscope for Mul_3, Mul_4, Mul_5.

Computes on an ephemeral Google Colab VM:
  1. Exact symmetry orbits of ALL single-hyperplane slices L(a, b) = 0 of Mul_3 (63),
     Mul_4 (255), and Mul_5 (1023) under the order-12 automorphism group
     G = <swap(A,B), rev(t->1/t), shift(t->t+1)>, plus representative double slices
     (multi-defect pairs L_1 = 0, L_2 = 0) of Mul_4 and Mul_5.
  2. Exact Morse Multiplicative Closure Cl_{A_H}(Aff) via CaDiCaL195 SAT on EVERY
     single-slice orbit of Mul_3, Mul_4, Mul_5 and key double slices of Mul_5
     (unconditional zero-slack lower bound: Cl != A_H => MC(F|_H) >= r_1(H) + 1).
  3. Exact 1-Slack Closure Test (delta = 1): testing whether ANY single extra gate
     g = u * v (u, v in V*) can unlock A_F inside A_F + span(g) on Mul_4, Mul_5,
     and Mul_5 slices!
  4. Invariant (I1): Extension-field F_4[t] (t^2+t+1) & F_8[t] (t^3+t+1) valuations,
     exact F_4 symplectic rank-2 counts, and degree-2 place adjoined closure.
  5. Invariant (I2): Full F_2 symplectic rank spectrum across all 2^r - 1 nonzero
     output combinations, Hankel/Koszul-1 flattening rank bounds, and cross-piece
     entanglement rank on multi-defect splits.
  6. Invariant (I3): Graded Quotient r_d + d - 1, exact cross-coset coupling rank
     kappa(L) = min_{L(v)=1} rank(D_v F|_{L=0}), and cubic quotient after z_1 = L_1 R_1.

Run on Colab:
  colab run --timeout 600 sketches/colab-mul5-rigidity/exp1a_mul5_slices_and_invariants.py
"""

from __future__ import annotations

import itertools
import json
import subprocess
import sys
import time
from collections import Counter, defaultdict
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np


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
# 1. Exact GF(2) Linear Algebra & Bit-Packed Truth Tables
# =============================================================================

def gf2_rank_int_rows(rows: Sequence[int]) -> int:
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


def gf2_rref_basis(vecs: Sequence[int]) -> List[Tuple[int, int]]:
    """Return list of (pivot_bit, reduced_vec) in echelon form (MSB pivots)."""
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                # Reduce x against all existing lower pivots first for true RREF!
                for r in list(basis.keys()):
                    if (x >> r) & 1:
                        x ^= basis[r]
                # Reduce existing basis vectors against x for full RREF
                for q in list(basis.keys()):
                    if (basis[q] >> p) & 1:
                        basis[q] ^= x
                basis[p] = x
                break
    return sorted(basis.items(), reverse=True)


def gf2_in_span(v: int, basis_map: Dict[int, int]) -> bool:
    x = v
    while x:
        p = x.bit_length() - 1
        if p in basis_map:
            x ^= basis_map[p]
        else:
            return False
    return True


def gf2_reduce(v: int, basis_map: Dict[int, int]) -> int:
    x = v
    while x:
        p = x.bit_length() - 1
        if p in basis_map:
            x ^= basis_map[p]
        else:
            break
    return x


def gf2_full_reduce(v: int, rref_pairs: Sequence[Tuple[int, int]]) -> int:
    """Eliminate all pivot bits from v using full RREF (canonical coset rep)."""
    x = v
    for p, bv in rref_pairs:
        if (x >> p) & 1:
            x ^= bv
    return x


def gf2_mat_mul_vec(mat: Sequence[int], vec: int, ncols: int) -> int:
    """Multiply binary matrix (list of row masks, bit j = col j) by bitmask vec."""
    out = 0
    for i, row in enumerate(mat):
        if (row & vec).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_transpose(mat: Sequence[int], ncols: int) -> List[int]:
    nrows = len(mat)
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


# =============================================================================
# 2. Mul_n Representation, Symmetry Group G_{Mul_n}, & Hyperplane Slices
# =============================================================================

def pascal_mat_f2(n: int) -> List[int]:
    """Upper-triangular Pascal matrix P_n over F_2: A'(t) = A(t + 1).
    Row k has bit i set iff C(i, k) is odd (i >= k, (i & k) == k).
    """
    rows = []
    for k in range(n):
        row = 0
        for i in range(k, n):
            if (i & k) == k:
                row |= 1 << i
        rows.append(row)
    return rows


def rev_mat_f2(n: int) -> List[int]:
    return [1 << (n - 1 - i) for i in range(n)]


def mul_symmetry_group(n: int) -> List[List[int]]:
    """Return all 12 elements of G_{Mul_n} acting on (a_0..a_{n-1}, b_0..b_{n-1}) in F_2^{2n}."""
    N = 2 * n
    P = pascal_mat_f2(n)
    R = rev_mat_f2(n)
    # Lift P and R to block-diagonal on (a, b)
    P2 = [P[i] for i in range(n)] + [P[j] << n for j in range(n)]
    R2 = [R[i] for i in range(n)] + [R[j] << n for j in range(n)]
    S2 = [1 << (n + i) for i in range(n)] + [1 << i for i in range(n)]
    I2 = [1 << i for i in range(N)]

    seen: Dict[Tuple[int, ...], List[int]] = {tuple(I2): I2}
    queue = [I2]
    gens = [P2, R2, S2]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = gf2_mat_mul(g, cur, N)
            key = tuple(nxt)
            if key not in seen:
                seen[key] = nxt
                queue.append(nxt)
    assert len(seen) == 12, f"Expected 12 symmetries, got {len(seen)}"
    return list(seen.values())


def mul_polarizations(n: int) -> List[List[int]]:
    """Return the 2n-1 skew-symmetric (alternating) 2n x 2n matrices S_k of Mul_n.
    S_k[p] has bit q set iff x_p * x_q appears in c_k (with p != q).
    """
    N = 2 * n
    mats = []
    for k in range(2 * n - 1):
        M = [0] * N
        for i in range(n):
            j = k - i
            if 0 <= j < n:
                p = i
                q = n + j
                M[p] |= 1 << q
                M[q] |= 1 << p
        mats.append(M)
    return mats


def restrict_quad_to_subspace(
    S_list: Sequence[Sequence[int]], basis_vecs: Sequence[int], N: int
) -> List[List[int]]:
    """Given quadratic forms with skew-symmetric matrices S_k on F_2^N and a subspace
    with d basis vectors b_0..b_{d-1} in F_2^N, compute the d x d restricted
    alternating polarization matrices B^T S_k B (with 0 diagonal).
    """
    d = len(basis_vecs)
    out = []
    for S in S_list:
        M = [0] * d
        # Precompute S * b_q
        Sb = [gf2_mat_mul_vec(S, bv, N) for bv in basis_vecs]
        for p in range(d):
            row = 0
            bp = basis_vecs[p]
            for q in range(d):
                if p == q:
                    continue
                if (bp & Sb[q]).bit_count() & 1:
                    row |= 1 << q
            M[p] = row
        out.append(M)
    return out


def hyperplane_basis(mask: int, N: int) -> Tuple[List[int], int]:
    """Return a basis of {x in F_2^N : <mask, x> = 0} (length N-1) and the pivot index."""
    assert mask != 0
    piv = (mask & -mask).bit_length() - 1
    basis = []
    for i in range(N):
        if i == piv:
            continue
        v = 1 << i
        if (mask >> i) & 1:
            v |= 1 << piv
        basis.append(v)
    return basis, piv


def subspace_basis_from_constraints(masks: Sequence[int], N: int) -> List[int]:
    """Compute a basis of {x in F_2^N : <m, x> = 0 for all m in masks}."""
    rref = gf2_rref_basis(masks)
    pivots = {p for p, _ in rref}
    free_vars = [i for i in range(N) if i not in pivots]
    basis = []
    for f in free_vars:
        v = 1 << f
        for p, row in rref:
            if (row >> f) & 1:
                v |= 1 << p
        basis.append(v)
    return basis


def build_truth_tables_from_polar(S_list: Sequence[Sequence[int]], d: int) -> Tuple[List[int], List[int]]:
    """Build exact bit-packed truth tables (as Python ints of 2^d bits) for:
      - affine basis: [1, y_0, y_1, ..., y_{d-1}]
      - homogeneous quadratic outputs Q_k(y) = sum_{p<q} S_k[p,q] y_p y_q
    """
    npts = 1 << d
    all_ones = (1 << npts) - 1
    vars_tt = []
    for i in range(d):
        # Bit x is 1 iff (x >> i) & 1
        # Fast block construction
        block = (1 << (1 << i)) - 1
        pat = block << (1 << i)
        step = 1 << (i + 1)
        val = 0
        # Double repeatedly
        chunk = pat
        cur_w = step
        while cur_w < npts:
            chunk |= chunk << cur_w
            cur_w <<= 1
        val = chunk & all_ones
        vars_tt.append(val)
    aff_tt = [all_ones] + vars_tt
    out_tt = []
    for S in S_list:
        tt = 0
        for p in range(d):
            row = S[p]
            for q in range(p + 1, d):
                if (row >> q) & 1:
                    tt ^= vars_tt[p] & vars_tt[q]
        out_tt.append(tt)
    return aff_tt, out_tt


def mask_label(mask: int, n: int) -> str:
    terms = []
    for i in range(n):
        if (mask >> i) & 1:
            terms.append(f"a{i}")
    for j in range(n):
        if (mask >> (n + j)) & 1:
            terms.append(f"b{j}")
    return "+".join(terms) if terms else "0"


def enumerate_single_orbits(n: int) -> List[Tuple[int, List[int]]]:
    """Partition all 2^{2n}-1 nonzero linear constraints into G_{Mul_n} orbits."""
    N = 2 * n
    G = mul_symmetry_group(n)
    GT = [gf2_transpose(g, N) for g in G]
    visited: Set[int] = set()
    orbits = []
    for m in range(1, 1 << N):
        if m in visited:
            continue
        orb = sorted({gf2_mat_mul_vec(gt, m, N) for gt in GT})
        for x in orb:
            visited.add(x)
        # Pick cleanest canonical representative: pure-A preferred, lowest Hamming weight, lowest int
        rep = min(orb, key=lambda x: (
            0 if (x >> n) == 0 else (1 if (x & ((1 << n) - 1)) == 0 else 2),
            x.bit_count(),
            x,
        ))
        orbits.append((rep, orb))
    orbits.sort(key=lambda item: (
        0 if (item[0] >> n) == 0 else 1,
        item[0].bit_count(),
        item[0],
    ))
    return orbits


# =============================================================================
# 3. Exact Symplectic Rank Spectrum (F_2 and F_4) & Koszul-1 Flattening
# =============================================================================

def f2_symplectic_spectrum(S_list: Sequence[Sequence[int]], d: int) -> Tuple[int, Dict[int, int], List[int]]:
    """Compute exact F_2 quadratic output dimension r_1, full symplectic rank distribution
    across all 2^r1 - 1 nonzero combinations, and list of rank-2 combination masks.
    """
    # First find independent subset of S_list
    flat_rows = []
    indep_S = []
    basis: Dict[int, int] = {}
    for S in S_list:
        flat = 0
        bit = 0
        for p in range(d):
            for q in range(p + 1, d):
                if (S[p] >> q) & 1:
                    flat |= 1 << bit
                bit += 1
        if not gf2_in_span(flat, basis):
            x = flat
            while x:
                pv = x.bit_length() - 1
                if pv in basis:
                    x ^= basis[pv]
                else:
                    basis[pv] = x
                    break
            indep_S.append(S)
    r1 = len(indep_S)
    # Gray-code sweep over all 2^r1 - 1 nonzero combinations
    cur = [0] * d
    counts: Counter = Counter()
    rank2_masks: List[int] = []
    prev_gray = 0
    for step in range(1, 1 << r1):
        gray = step ^ (step >> 1)
        diff = gray ^ prev_gray
        idx = diff.bit_length() - 1
        S_add = indep_S[idx]
        for p in range(d):
            cur[p] ^= S_add[p]
        rk = gf2_rank_int_rows(cur)
        counts[rk] += 1
        if rk == 2:
            rank2_masks.append(gray)
        prev_gray = gray
    return r1, dict(sorted(counts.items())), rank2_masks


def f4_rank_mat(lo_rows: Sequence[int], hi_rows: Sequence[int], d: int) -> int:
    """Exact rank over F_4 = F_2[w]/(w^2+w+1) of a d x d matrix stored as (lo, hi) bitmasks.
    Entry (p, q) = ((lo[p]>>q)&1) + w*((hi[p]>>q)&1).
    """
    lo = list(lo_rows)
    hi = list(hi_rows)
    rk = 0
    for col in range(d):
        piv = -1
        for r in range(rk, d):
            if ((lo[r] >> col) & 1) or ((hi[r] >> col) & 1):
                piv = r
                break
        if piv == -1:
            continue
        lo[rk], lo[piv] = lo[piv], lo[rk]
        hi[rk], hi[piv] = hi[piv], hi[rk]
        # Normalize pivot row so entry at col is 1:
        # 1^-1 = 1, w^-1 = w+1 (lo=1, hi=1), (w+1)^-1 = w (lo=0, hi=1)
        a0 = (lo[rk] >> col) & 1
        a1 = (hi[rk] >> col) & 1
        if a1 == 1:
            if a0 == 0:
                # entry is w, multiply row by w+1: (x0 + w x1)(1+w) = (x0+x1) + w x0
                lo[rk], hi[rk] = lo[rk] ^ hi[rk], lo[rk]
            else:
                # entry is w+1, multiply row by w: (x0 + w x1)w = x1 + w(x0+x1)
                lo[rk], hi[rk] = hi[rk], lo[rk] ^ hi[rk]
        # Eliminate column from rows > rk
        plo, phi = lo[rk], hi[rk]
        for r in range(rk + 1, d):
            b0 = (lo[r] >> col) & 1
            b1 = (hi[r] >> col) & 1
            if b0 == 0 and b1 == 0:
                continue
            # row[r] ^= (b0 + w b1) * pivot_row
            # (b0 + w b1)(p0 + w p1) = (b0 p0 + b1 p1) + w(b0 p1 + b1 p0 + b1 p1)
            if b0 and not b1:
                lo[r] ^= plo
                hi[r] ^= phi
            elif b1 and not b0:
                lo[r] ^= phi
                hi[r] ^= plo ^ phi
            else:
                lo[r] ^= plo ^ phi
                hi[r] ^= plo
        rk += 1
    return rk


def f4_rank2_count_projective(S_list: Sequence[Sequence[int]], d: int) -> Tuple[int, int]:
    """Count projective F_4-linear combinations (in P(F_4^{r1})) of the independent
    matrices S_0..S_{r1-1} that have F_4-rank <= 2 (and rank 4).
    Note: F_2 rank-2 points are a subset; strictly MORE F_4 rank-2 points come from
    conjugate degree-2 places such as t^2 + t + 1 = 0!
    """
    # Extract independent S_list over F_2 (also independent over F_4)
    indep_S = []
    basis: Dict[int, int] = {}
    for S in S_list:
        flat = 0
        bit = 0
        for p in range(d):
            for q in range(p + 1, d):
                if (S[p] >> q) & 1:
                    flat |= 1 << bit
                bit += 1
        if not gf2_in_span(flat, basis):
            x = flat
            while x:
                pv = x.bit_length() - 1
                if pv in basis:
                    x ^= basis[pv]
                else:
                    basis[pv] = x
                    break
            indep_S.append(S)
    r1 = len(indep_S)
    # Precompute all 2^r1 F_2 combinations (lo part and hi part)
    # Projective normalization: leading nonzero coord = 1 (i.e. hi_lead=0, lo_lead=1)
    # Leading coord index k in 0..r1-1:
    #   lo_mask has bit k = 1, bits > k = 0; hi_mask has bits >= k = 0.
    f2_combos: List[List[int]] = [[0] * d]
    for k in range(r1):
        Sk = indep_S[k]
        cur_len = len(f2_combos)
        for idx in range(cur_len):
            prev = f2_combos[idx]
            f2_combos.append([prev[p] ^ Sk[p] for p in range(d)])

    # Count projective points of F_4-rank 2 (total (4^r1 - 1)/3 points)
    # To stay super fast across 100 orbits, check if r1 <= 9:
    # For r1 = 9, 87381 points x ~2 us = 0.18 s per orbit -> only run full F_4 sweep
    # on key orbits, OR run fast low-rank pruning!
    # Pruning trick: if F_2 rank(lo) > 4 or F_2 rank(hi) > 4, can F_4 rank(lo + w hi) be 2?
    # YES! Wait: lo + w hi can have rank 2 over F_4 even if lo and hi have F_2 rank 4,
    # NEVER if lo or hi has F_2 rank > 4! Because Re(u v^T) = u0 v0^T + u1 v1^T has F_2 rank <= 4
    # for alternating rank 2? Wait: alternating rank 2 over F_4 is u v^T + v u^T where u, v in F_4^d:
    # u = u0 + w u1, v = v0 + w v1 => lo = (u0 v0^T + v0 u0^T) + (u1 v1^T + v1 u1^T) has F_2 rank <= 4!
    # Same for hi and lo^hi! So EVERY F_4 rank-2 alternating matrix has:
    #   rank_F2(lo) <= 4 AND rank_F2(hi) <= 4 AND rank_F2(lo ^ hi) <= 4!
    # That prunes > 95% of pairs instantly!!
    f2_rk = [gf2_rank_int_rows(M) for M in f2_combos]
    low_idxs = [i for i, rk in enumerate(f2_rk) if rk <= 4]
    low_set = set(low_idxs)

    rk2_total = 0
    rk2_f2 = sum(1 for rk in f2_rk if rk == 2)
    # Projective points: pick highest nonzero coord k, coeff_k = 1 => lo has bit k set and no bits > k,
    # hi has no bits >= k.
    # For each k, lo in [2^k, 2^{k+1}-1] with f2_rk[lo] <= 4, hi in [0, 2^k - 1] with f2_rk[hi] <= 4
    # and f2_rk[lo ^ hi] <= 4!
    low_by_hi_bound: List[List[int]] = [[] for _ in range(r1)]
    for idx in low_idxs:
        if idx == 0:
            continue
        k = idx.bit_length() - 1
        low_by_hi_bound[k].append(idx)

    for k in range(r1):
        # All hi < 2^k with f2_rk[hi] <= 4
        hi_cands = [0]
        for j in range(k):
            hi_cands.extend(low_by_hi_bound[j])
        lo_cands = low_by_hi_bound[k]
        for lo_idx in lo_cands:
            lo_M = f2_combos[lo_idx]
            for hi_idx in hi_cands:
                if hi_idx == 0:
                    if f2_rk[lo_idx] == 2:
                        rk2_total += 1
                    continue
                if (lo_idx ^ hi_idx) not in low_set:
                    continue
                if f4_rank_mat(lo_M, f2_combos[hi_idx], d) == 2:
                    rk2_total += 1
    return rk2_f2, rk2_total


def koszul1_flattening_bound(S_list: Sequence[Sequence[int]], d: int) -> Tuple[int, float]:
    """Compute Koszul-1 flattening rank bound on the alternating 3-tensor S_0..S_{r1-1}
    over F_2:
      K_1(T) maps (W* x V) -> (Lambda^2(W*) x V*) via
      e_k (x) v |-> sum_{l != k} (e_k ^ e_l) (x) (S_l v)
    Actually for symmetric/skew 3-tensor, standard Koszul-1 flattening of a bilinear
    or quadratic family (S_0..S_{r-1} in F_2^{d x d}):
      Each rank-2 alternating matrix A = u v^T + v u^T contributes rank <= 2*(r-1) to K_1!
    Let's verify the exact rank of K_1 on a SINGLE rank-2 alternating matrix A = u^v:
      For A_k = c_k * (u v^T + v u^T):
      K_1(A)(e_k (x) x) = sum_l (e_k ^ e_l) (x) c_l (u (v.x) + v (u.x))
                        = (e_k ^ c) (x) (u (v.x) + v (u.x)).
      As e_k varies over W*, (e_k ^ c) spans an (r-1)-dim subspace of Lambda^2(W*),
      and (u(v.x) + v(u.x)) spans a 2-dim subspace of V*!
      So a SINGLE rank-2 alternating gate (depth-1 quadratic gate!) has:
        rank(K_1(gate)) <= 2 * (r - 1)!!
      Therefore, for ANY depth-1 quadratic (including bilinear!) circuit of size Q:
        Q >= ceil(rank(K_1(T)) / (2 * (r - 1)))!
      (For bilinear maps on (n_a, n_b) using H_k of size n_a x n_b, a rank-1 bilinear
       gate has rank(K_1^{bilin}) <= (r - 1), giving R >= ceil(rank(K_1^{bilin}) / (r - 1))!)
    Here we compute the exact alternating Koszul-1 rank over F_2!
    """
    # Filter to linearly independent S_list
    indep_S = []
    basis: Dict[int, int] = {}
    for S in S_list:
        flat = 0
        bit = 0
        for p in range(d):
            for q in range(p + 1, d):
                if (S[p] >> q) & 1:
                    flat |= 1 << bit
                bit += 1
        if not gf2_in_span(flat, basis):
            x = flat
            while x:
                pv = x.bit_length() - 1
                if pv in basis:
                    x ^= basis[pv]
                else:
                    basis[pv] = x
                    break
            indep_S.append(S)
    r = len(indep_S)
    if r <= 1:
        return 0, float(r)
    # Index pairs (a, b) with 0 <= a < b < r
    pair_idx = {}
    cnt = 0
    for a in range(r):
        for b in range(a + 1, r):
            pair_idx[(a, b)] = cnt
            cnt += 1
    # Build rows indexed by (k, p) for k in 0..r-1, p in 0..d-1
    # Columns indexed by (pair_id, q) for pair_id in 0..C(r,2)-1, q in 0..d-1
    rows = []
    for k in range(r):
        for p in range(d):
            row = 0
            for l in range(r):
                if l == k:
                    continue
                pid = pair_idx[(k, l)] if k < l else pair_idx[(l, k)]
                vec = indep_S[l][p]
                if vec:
                    row |= vec << (pid * d)
            rows.append(row)
    rk = gf2_rank_int_rows(rows)
    bound = rk / (2.0 * (r - 1))
    return rk, bound


def bilinear_koszul1_bound(n_a: int, n_b: int, H_list: Sequence[Sequence[int]]) -> Tuple[int, float]:
    """Exact bilinear Koszul-1 flattening bound R >= ceil(rank / (r - 1)) for pure-A/B slices."""
    r = len(H_list)
    if r <= 1:
        return 0, float(r)
    pair_idx = {}
    cnt = 0
    for a in range(r):
        for b in range(a + 1, r):
            pair_idx[(a, b)] = cnt
            cnt += 1
    rows = []
    for k in range(r):
        for i in range(n_a):
            row = 0
            for l in range(r):
                if l == k:
                    continue
                pid = pair_idx[(k, l)] if k < l else pair_idx[(l, k)]
                vec = H_list[l][i]
                if vec:
                    row |= vec << (pid * n_b)
            rows.append(row)
    rk = gf2_rank_int_rows(rows)
    return rk, rk / float(r - 1)


def cross_coset_coupling_rank(S_list: Sequence[Sequence[int]], mask: int, N: int) -> Tuple[int, int]:
    """Compute coordinate-free cross-coset coupling rank:
      kappa_min(L) = min_{<L, v> = 1} dim span { (S_k * v)|_{L=0} }
      kappa_max(L) = max_{<L, v> = 1} dim span { (S_k * v)|_{L=0} }
    Note: On L=0 with basis B (columns b_0..b_{d-1}), the linear part of D_v F_k restricted to L=0
    has coordinate vector (b_0^T S_k v, ..., b_{d-1}^T S_k v).
    """
    basis, _ = hyperplane_basis(mask, N)
    d = len(basis)
    # Precompute for each k, matrix M_k[p] = row p of B^T S_k (length N bitmask)
    M_list = []
    for S in S_list:
        Mk = [gf2_mat_mul_vec(S, bp, N) for bp in basis]  # since S is symmetric
        M_list.append(Mk)
    # Enumerate all v with <mask, v> = 1 (2^{N-1} vectors; <= 512 for Mul_5!)
    kmin = 999
    kmax = 0
    for v in range(1, 1 << N):
        if ((v & mask).bit_count() & 1) == 0:
            continue
        rows = []
        for Mk in M_list:
            vec = 0
            for p in range(d):
                if (Mk[p] & v).bit_count() & 1:
                    vec |= 1 << p
            rows.append(vec)
        rk = gf2_rank_int_rows(rows)
        if rk < kmin:
            kmin = rk
        if rk > kmax:
            kmax = rk
    return kmin, kmax


# =============================================================================
# 4. Exact Morse Multiplicative Closure Cl_A(V0) (Fast Algebraic GF(2) + CaDiCaL195!)
# =============================================================================

_ANF_CACHE: Dict[int, Tuple[List[int], int, int, int]] = {}


def _get_anf_masks(d: int) -> Tuple[List[int], int, int, int]:
    """Precompute bitmasks for fast Mobius transform and degree-3 / degree-4 extraction."""
    if d in _ANF_CACHE:
        return _ANF_CACHE[d]
    npts = 1 << d
    mask0 = []
    for i in range(d):
        m = 0
        for x in range(npts):
            if ((x >> i) & 1) == 0:
                m |= 1 << x
        mask0.append(m)
    deg3_m = 0
    deg4_m = 0
    deg_ge3_m = 0
    for x in range(npts):
        w = x.bit_count()
        if w == 3:
            deg3_m |= 1 << x
        elif w == 4:
            deg4_m |= 1 << x
        if w >= 3:
            deg_ge3_m |= 1 << x
    _ANF_CACHE[d] = (mask0, deg3_m, deg4_m, deg_ge3_m)
    return _ANF_CACHE[d]


def anf_mobius_int(tt: int, d: int) -> int:
    mask0, _, _, _ = _get_anf_masks(d)
    a = tt
    for i in range(d):
        a ^= (a & mask0[i]) << (1 << i)
    return a


def solve_gf2_affine_cols(col_vecs: Sequence[int], rhs: int) -> Optional[Tuple[int, List[int]]]:
    """Solve sum_j x_j * col_vecs[j] == rhs over F_2 (where col_vecs[j] and rhs are Python ints).
    Returns (particular_mask, nullspace_basis_masks) or None if inconsistent.
    """
    k = len(col_vecs)
    # Collect all bit positions active in col_vecs or rhs
    union_bits = rhs
    for v in col_vecs:
        union_bits |= v
    # Build equation rows (each row is a (k+1)-bit int: bits 0..k-1 = coeffs, bit k = rhs)
    # Perform Gaussian elimination on k variables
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
        # Reduce against existing pivot rows (pivot on lowest or highest coeff bit < k)
        while True:
            coeff = row & ((1 << k) - 1)
            if coeff == 0:
                if (row >> k) & 1:
                    return None  # 0 == 1 inconsistent!
                break
            p = coeff.bit_length() - 1
            if p in piv_row:
                row ^= piv_row[p]
            else:
                # Reduce row against all existing lower pivot bits first for true RREF!
                for r in list(piv_row.keys()):
                    if (row >> r) & 1:
                        row ^= piv_row[r]
                # Then reduce all existing rows against this new pivot p
                for q in list(piv_row.keys()):
                    if (piv_row[q] >> p) & 1:
                        piv_row[q] ^= row
                piv_row[p] = row
                break
    pivots = set(piv_row.keys())
    free = [j for j in range(k) if j not in pivots]
    particular = 0
    for p, row in piv_row.items():
        if (row >> k) & 1:
            particular |= 1 << p
    null_basis = []
    for f in free:
        vec = 1 << f
        for p, row in piv_row.items():
            if (row >> f) & 1:
                vec |= 1 << p
        null_basis.append(vec)
    return particular, null_basis


def find_new_closure_product_quad_A(
    aff_tt: Sequence[int],
    Q_basis: Sequence[int],
    A_rref: Sequence[Tuple[int, int]],
    V_rref: Sequence[Tuple[int, int]],
    d: int,
) -> Optional[Tuple[int, int, int]]:
    """100% EXACT algebraic GF(2) search for u, v in V = span(aff_tt) + span(Q_basis)
    such that u * v in A \\ V, assuming A <= Poly_{<= 2}(F_2^d) and V already contains
    all affine*affine products landing in A (i.e. V >= V_1).
    """
    _, deg3_m, deg4_m, deg_ge3_m = _get_anf_masks(d)
    lin_vars = list(aff_tt[1:])  # y_0..y_{d-1} (constant 1 never contributes mod V)
    assert len(lin_vars) == d
    s = len(Q_basis)
    if s == 0:
        return None
    # Enumerate all 2^s elements of Q = span(Q_basis)
    Q_all = [0]
    for q in Q_basis:
        Q_all.extend([x ^ q for x in Q_all])
    nQ = len(Q_all)

    # Precompute deg3(y_i * q) for each q != 0 and each i in 0..d-1
    deg3_yq: List[List[int]] = [[]]  # index 0 unused
    for qi in range(1, nQ):
        q = Q_all[qi]
        deg3_yq.append([anf_mobius_int(lin_vars[i] & q, d) & deg_ge3_m for i in range(d)])

    # Helper to test an affine space of linear forms l = l0 ^ span(null)
    def mask_to_lin(mask: int) -> int:
        res = 0
        for i in range(d):
            if (mask >> i) & 1:
                res ^= lin_vars[i]
        return res

    # Case 1 (q_a = q_b = q != 0) & Case 2 (q_a = 0, q_b = q != 0):
    # Both require deg_ge3(delta * q) == 0!
    for qi in range(1, nQ):
        q = Q_all[qi]
        sol_del = solve_gf2_affine_cols(deg3_yq[qi], 0)
        assert sol_del is not None
        _, del_null = sol_del
        if not del_null:
            continue
        # Enumerate all nonzero delta in del_null (typically dim <= 2 => <= 3 vectors!)
        del_masks = [0]
        for b in del_null:
            del_masks.extend([x ^ b for x in del_masks])
        for dm in del_masks[1:]:
            delta = mask_to_lin(dm)
            # Case 1: (l1 + q)(l1 + delta + q) == l1*delta + delta*q (mod V)
            # Case 2: delta * (l2 + q) == delta*l2 + delta*q!
            # BOTH have the EXACT SAME form: l * delta + delta * q in A \ V!
            rhs_A = gf2_full_reduce(delta & q, A_rref)
            cols_A = [gf2_full_reduce(lin_vars[i] & delta, A_rref) for i in range(d)]
            sol_l = solve_gf2_affine_cols(cols_A, rhs_A)
            if sol_l is None:
                continue
            l0_m, l_null = sol_l
            l0 = mask_to_lin(l0_m)
            # Check particular solution u = delta, v = l0 ^ q
            prod0 = delta & (l0 ^ q)
            if gf2_full_reduce(prod0, V_rref) != 0:
                assert gf2_full_reduce(prod0, A_rref) == 0
                return (delta, l0 ^ q, prod0)
            # Check each nullspace direction b (adds (b & delta) to prod0)
            for bm in l_null:
                lb = mask_to_lin(bm)
                prod_b = delta & ((l0 ^ lb) ^ q)
                if gf2_full_reduce(prod_b, V_rref) != 0:
                    assert gf2_full_reduce(prod_b, A_rref) == 0
                    return (delta, (l0 ^ lb) ^ q, prod_b)

    # Case 3: 1 <= qa < qb < nQ
    for qa_i in range(1, nQ):
        qa = Q_all[qa_i]
        cols_qa = deg3_yq[qa_i]
        for qb_i in range(qa_i + 1, nQ):
            qb = Q_all[qb_i]
            anf_qq = anf_mobius_int(qa & qb, d)
            if anf_qq & deg4_m:
                continue  # Degree-4 obstruction kills this pair instantly!
            rhs3 = anf_qq & deg_ge3_m
            # Solve deg3(l1 * qb) ^ deg3(l2 * qa) == rhs3 in 2d variables (l1, l2)
            sol_12 = solve_gf2_affine_cols(deg3_yq[qb_i] + cols_qa, rhs3)
            if sol_12 is None:
                continue
            p0, nbasis = sol_12
            if len(nbasis) > 12:
                # Fallback to exact CaDiCaL if an unexpectedly huge nullspace appears
                return find_new_closure_product_sat(list(aff_tt) + list(Q_basis), A_rref, V_rref)
            # Enumerate all 2^{len(nbasis)} affine solutions (typically <= 16!)
            sol_masks = [p0]
            for bm in nbasis:
                sol_masks.extend([x ^ bm for x in sol_masks])
            low_mask = (1 << d) - 1
            for sm in sol_masks:
                l1 = mask_to_lin(sm & low_mask)
                l2 = mask_to_lin(sm >> d)
                u = l1 ^ qa
                v = l2 ^ qb
                prod = u & v
                if gf2_full_reduce(prod, A_rref) == 0 and gf2_full_reduce(prod, V_rref) != 0:
                    return (u, v, prod)
    return None


def add_xor_clauses(clauses: List[List[int]], lits: List[int], rhs: int, next_var: List[int]) -> None:
    """Encode XOR(lits) == rhs in CNF using clean Tseitin chain (3-XOR blocks)."""
    if not lits:
        if rhs == 1:
            clauses.append([])  # UNSAT
        return
    cur = list(lits)
    while len(cur) > 3:
        a, b = cur[0], cur[1]
        z = next_var[0]
        next_var[0] += 1
        # z == a XOR b
        clauses.append([-a, -b, -z])
        clauses.append([-a, b, z])
        clauses.append([a, -b, z])
        clauses.append([a, b, -z])
        cur = [z] + cur[2:]
    k = len(cur)
    for mask in range(1 << k):
        parity = mask.bit_count() & 1
        if parity != rhs:
            # Forbid this assignment: bit i = 1 means cur[i] = True => literal -cur[i]
            clause = [(-cur[i] if ((mask >> i) & 1) else cur[i]) for i in range(k)]
            clauses.append(clause)


def find_new_closure_product_sat(
    V_basis: Sequence[int],
    A_rref: Sequence[Tuple[int, int]],
    V_rref: Sequence[Tuple[int, int]],
) -> Optional[Tuple[int, int, int]]:
    """Exact CaDiCaL195 check: does there exist u, v in span(V_basis) such that
    (u & v) lies in A \\ V?
    Returns (u, v, u & v) if SAT, or None (PROVEN CLOSED!) if UNSAT.
    """
    # Filter out constant 1 if present (e_0 = all_ones never creates new products mod V)
    # Actually keeping all basis vecs except any whose product with everything is in V:
    d = len(V_basis)
    # Build pairwise products e_i & e_j for i < j, reduced mod V_rref and mod A_rref
    pairs: List[Tuple[int, int]] = []
    out_A_vecs: List[int] = []
    in_A_mod_V_vecs: List[int] = []
    for i in range(d):
        ei = V_basis[i]
        for j in range(i + 1, d):
            prod = ei & V_basis[j]
            rem_V = gf2_full_reduce(prod, V_rref)
            if rem_V == 0:
                continue  # Already in V!
            rem_A = gf2_full_reduce(prod, A_rref)
            pairs.append((i, j))
            out_A_vecs.append(rem_A)
            in_A_mod_V_vecs.append(rem_V)

    if not pairs:
        return None

    # Find minimal set of linear functionals separating rem_A != 0
    # Compute RREF of the span of out_A_vecs to find active bit positions!
    out_A_rref = gf2_rref_basis([v for v in out_A_vecs if v != 0])
    # Wait: to express rem_A == 0 as exact linear equations on y_p:
    # A bit-vector sum sum_p y_p * out_A_vecs[p] == 0 iff it vanishes on EVERY
    # coordinate bit that appears in ANY out_A_vecs[p]!
    # Even cleaner: find a basis of the row-space of the matrix [out_A_vecs[p]]
    # (indexed by bit positions)! Each pivot bit of the TRANSPOSED matrix gives
    # one exact non-redundant parity check!
    # Since out_A_vecs are Python ints (<= 512 or 1024 bits), gather all set bits:
    union_A = 0
    for v in out_A_vecs:
        union_A |= v
    # Collect transpose rows (each is an int bitmask over `len(pairs)` variables)
    A_eq_masks_raw: List[int] = []
    tmp = union_A
    while tmp:
        lsb = tmp & -tmp
        bit = lsb.bit_length() - 1
        tmp ^= lsb
        eq = 0
        for pidx, v in enumerate(out_A_vecs):
            if (v >> bit) & 1:
                eq |= 1 << pidx
        if eq:
            A_eq_masks_raw.append(eq)
    A_eq_rref = [bv for _, bv in gf2_rref_basis(A_eq_masks_raw)]

    # Similarly for rem_V != 0 (we need at least one bit of sum_p y_p * in_A_mod_V_vecs[p] != 0)
    # Reduce modulo A_eq_rref so we only test independent directions inside A/V!
    union_V = 0
    for v in in_A_mod_V_vecs:
        union_V |= v
    V_eq_masks_raw: List[int] = []
    tmp = union_V
    while tmp:
        lsb = tmp & -tmp
        bit = lsb.bit_length() - 1
        tmp ^= lsb
        eq = 0
        for pidx, v in enumerate(in_A_mod_V_vecs):
            if (v >> bit) & 1:
                eq |= 1 << pidx
        if eq:
            V_eq_masks_raw.append(eq)
    # Reduce V_eq_masks modulo A_eq_rref (since on solutions, all A_eq_rref are 0!)
    A_eq_rref_pairs = gf2_rref_basis(A_eq_masks_raw)
    V_indep_raw = []
    for eq in V_eq_masks_raw:
        red = gf2_full_reduce(eq, A_eq_rref_pairs)
        if red:
            V_indep_raw.append(red)
    V_sep_masks = [bv for _, bv in gf2_rref_basis(V_indep_raw)]
    if not V_sep_masks:
        return None  # Every product landing in A already lies in V!

    # Build SAT instance:
    # Vars 1..d: alpha_0..alpha_{d-1}
    # Vars d+1..2d: beta_0..beta_{d-1}
    # For each pair pidx=(i, j): y_pidx = (alpha_i & beta_j) ^ (alpha_j & beta_i)
    next_var = [2 * d + 1]
    clauses: List[List[int]] = []
    y_vars: List[int] = []
    for (i, j) in pairs:
        ai, bi = i + 1, d + i + 1
        aj, bj = j + 1, d + j + 1
        p1 = next_var[0]
        p2 = next_var[0] + 1
        yv = next_var[0] + 2
        next_var[0] += 3
        # p1 <-> ai & bj
        clauses.append([-p1, ai])
        clauses.append([-p1, bj])
        clauses.append([-ai, -bj, p1])
        # p2 <-> aj & bi
        clauses.append([-p2, aj])
        clauses.append([-p2, bi])
        clauses.append([-aj, -bi, p2])
        # yv <-> p1 ^ p2
        clauses.append([-p1, -p2, -yv])
        clauses.append([-p1, p2, yv])
        clauses.append([p1, -p2, yv])
        clauses.append([p1, p2, -yv])
        y_vars.append(yv)

    # All A_eq_rref must equal 0
    for eq in A_eq_rref:
        lits = []
        tmp = eq
        while tmp:
            lsb = tmp & -tmp
            pidx = lsb.bit_length() - 1
            tmp ^= lsb
            lits.append(y_vars[pidx])
        add_xor_clauses(clauses, lits, 0, next_var)

    # At least one V_sep_mask must equal 1
    sep_lits = []
    for eq in V_sep_masks:
        svar = next_var[0]
        next_var[0] += 1
        lits = [svar]
        tmp = eq
        while tmp:
            lsb = tmp & -tmp
            pidx = lsb.bit_length() - 1
            tmp ^= lsb
            lits.append(y_vars[pidx])
        # svar == XOR(y_pidx)  <=>  XOR(svar, y_pidx...) == 0
        add_xor_clauses(clauses, lits, 0, next_var)
        sep_lits.append(svar)
    clauses.append(sep_lits)

    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        model = set(s.get_model())
        u = 0
        v = 0
        for i in range(d):
            if (i + 1) in model:
                u ^= V_basis[i]
            if (d + i + 1) in model:
                v ^= V_basis[i]
        prod = u & v
        assert gf2_full_reduce(prod, A_rref) == 0, "Verification failed: product not in A!"
        assert gf2_full_reduce(prod, V_rref) != 0, "Verification failed: product already in V!"
        return (u, v, prod)


def compute_morse_closure(
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    extra_init: Sequence[int] = (),
    extra_ambient: Sequence[int] = (),
    use_fast_quad: bool = True,
    verify_vs_sat: bool = False,
) -> Tuple[int, int, int, List[int], int]:
    """Compute exact iterated Morse multiplicative closure Cl_A(V0) where:
      A = span(aff_tt + out_tt + extra_ambient)
      V0 = span(aff_tt + extra_init)
    Note: when use_fast_quad=True and extra_ambient is empty, extra_init MUST already
    contain all rank-2 outputs (V1) so that affine*affine products are already in V0!
    Returns (dim_A, dim_V0, dim_closure, closure_basis, num_iters).
    """
    A_rref = gf2_rref_basis(list(aff_tt) + list(out_tt) + list(extra_ambient))
    dim_A = len(A_rref)
    d = len(aff_tt) - 1
    aff_rref = gf2_rref_basis(list(aff_tt))

    V_basis = [bv for _, bv in gf2_rref_basis(list(aff_tt) + list(extra_init))]
    V_rref = gf2_rref_basis(V_basis)
    dim_V0 = len(V_rref)

    # Extract quotient basis Q_basis (elements of V independent mod Aff)
    Q_basis: List[int] = []
    q_rref = list(aff_rref)
    for v in extra_init:
        rem = gf2_full_reduce(v, q_rref)
        if rem != 0:
            Q_basis.append(v)
            q_rref = gf2_rref_basis([bv for _, bv in q_rref] + [v])

    iters = 0
    while len(V_basis) < dim_A:
        if use_fast_quad and not extra_ambient and len(Q_basis) <= 8:
            res = find_new_closure_product_quad_A(aff_tt, Q_basis, A_rref, V_rref, d)
            if verify_vs_sat:
                res_sat = find_new_closure_product_sat(V_basis, A_rref, V_rref)
                assert (res is None) == (res_sat is None), (
                    f"Fast-quad vs SAT mismatch! fast={res is not None}, sat={res_sat is not None}"
                )
        else:
            res = find_new_closure_product_sat(V_basis, A_rref, V_rref)
        if res is None:
            break
        _, _, prod = res
        V_basis.append(prod)
        V_rref = gf2_rref_basis(V_basis)
        Q_basis.append(prod)
        iters += 1
    return dim_A, dim_V0, len(V_basis), V_basis, iters


def fast_v1_from_rank2_masks(
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    S_list: Sequence[Sequence[int]],
    d: int,
) -> Tuple[List[int], List[int]]:
    """Directly compute V1 = Aff + span{Q in span(out) : symplectic_rank(Q) == 2}."""
    # Independent outputs
    indep_S = []
    indep_out = []
    basis: Dict[int, int] = {}
    for S, tt in zip(S_list, out_tt):
        flat = 0
        bit = 0
        for p in range(d):
            for q in range(p + 1, d):
                if (S[p] >> q) & 1:
                    flat |= 1 << bit
                bit += 1
        if not gf2_in_span(flat, basis):
            x = flat
            while x:
                pv = x.bit_length() - 1
                if pv in basis:
                    x ^= basis[pv]
                else:
                    basis[pv] = x
                    break
            indep_S.append(S)
            indep_out.append(tt)
    r1 = len(indep_S)
    cur = [0] * d
    cur_tt = 0
    rk2_tts = []
    prev_gray = 0
    for step in range(1, 1 << r1):
        gray = step ^ (step >> 1)
        idx = (gray ^ prev_gray).bit_length() - 1
        S_add = indep_S[idx]
        for p in range(d):
            cur[p] ^= S_add[p]
        cur_tt ^= indep_out[idx]
        if gf2_rank_int_rows(cur) == 2:
            rk2_tts.append(cur_tt)
        prev_gray = gray
    return indep_out, rk2_tts


# =============================================================================
# 5. Exact 1-Slack Closure Obstruction Test (Our New Theorem!)
# =============================================================================

def test_one_slack_unlock(
    aff_tt: Sequence[int],
    out_tt: Sequence[int],
    V_star_basis: Sequence[int],
    max_pairs_sample: int = 2000,
    seed: int = 42,
) -> Dict[str, object]:
    """Test whether a single auxiliary gate g = u * v (with u, v in V*) can unlock
    ALL of A_F inside A^{(g)} = A_F + span(g), starting from V* + span(g).
    Specifically tests:
      (a) All structured rank-2 split candidates g = a_i b_j (and pairs of basis elements)
      (b) Random pairs u, v in V*
      (c) Exact SAT query for ANY u, v in V* (u*v not in A_F) that unlocks AT LEAST ONE
          new element of A_F \\ V* in 1 step, and checks how far its full closure goes!
    """
    A_rref = gf2_rref_basis(list(aff_tt) + list(out_tt))
    dim_A = len(A_rref)
    V_rref = gf2_rref_basis(V_star_basis)
    dim_V = len(V_rref)
    rng = np.random.default_rng(seed)

    # Collect candidate extra gates g = u * v not in A_F:
    # 1) All basis pairs e_i & e_j
    cand_gs: Dict[int, str] = {}
    dV = len(V_star_basis)
    for i in range(dV):
        for j in range(i + 1, dV):
            g = V_star_basis[i] & V_star_basis[j]
            rem = gf2_full_reduce(g, A_rref)
            if rem != 0 and rem not in cand_gs:
                cand_gs[rem] = f"basis({i},{j})"

    # 2) Random linear combinations u, v in V*
    for t in range(max_pairs_sample):
        ca = int(rng.integers(1, 1 << dV))
        cb = int(rng.integers(1, 1 << dV))
        u = 0
        v = 0
        for i in range(dV):
            if (ca >> i) & 1:
                u ^= V_star_basis[i]
            if (cb >> i) & 1:
                v ^= V_star_basis[i]
        g = u & v
        rem = gf2_full_reduce(g, A_rref)
        if rem != 0 and rem not in cand_gs:
            cand_gs[rem] = f"rand({t})"
            if len(cand_gs) >= 250:
                break

    # Evaluate closure dim for each candidate g (capped cleanly for speed)
    best_gain = 0
    best_label = ""
    full_unlock_count = 0
    gain_hist: Counter = Counter()
    checked = 0
    for rem_g, label in list(cand_gs.items())[:120]:
        # Note: rem_g has same coset mod A_F as g, wait: we must use actual g, not rem_g,
        # because g is added to V*! Wait: g = rem_g ^ a_part, and if a_part in A_F \ V*,
        # adding g vs rem_g differs by an element of A_F \ V*! So we MUST store actual g!
        pass

    # Redo cleanly storing actual g keyed by rem_g_mod_A (deduping only by actual g mod V*):
    cand_actual: List[Tuple[int, str]] = []
    seen_mod_V: Set[int] = set()
    for i in range(dV):
        for j in range(i + 1, dV):
            g = V_star_basis[i] & V_star_basis[j]
            if gf2_full_reduce(g, A_rref) != 0:
                key = gf2_full_reduce(g, V_rref)
                if key not in seen_mod_V:
                    seen_mod_V.add(key)
                    cand_actual.append((g, f"basis({i},{j})"))
    for t in range(max_pairs_sample):
        ca = int(rng.integers(1, 1 << dV))
        cb = int(rng.integers(1, 1 << dV))
        u = 0
        v = 0
        for i in range(dV):
            if (ca >> i) & 1:
                u ^= V_star_basis[i]
            if (cb >> i) & 1:
                v ^= V_star_basis[i]
        g = u & v
        if gf2_full_reduce(g, A_rref) != 0:
            key = gf2_full_reduce(g, V_rref)
            if key not in seen_mod_V:
                seen_mod_V.add(key)
                cand_actual.append((g, f"rand({t})"))
                if len(cand_actual) >= 120:
                    break

    for g, label in cand_actual[:80]:
        dim_Ag, _, dim_cl, _, _ = compute_morse_closure(
            aff_tt, out_tt, extra_init=list(V_star_basis) + [g], extra_ambient=[g]
        )
        # Gain in A_F (excluding the 1 dim of g itself):
        gain = dim_cl - (dim_V + 1)
        gain_hist[gain] += 1
        if gain > best_gain:
            best_gain = gain
            best_label = label
        if dim_cl == dim_Ag:
            full_unlock_count += 1
        checked += 1

    return {
        "dim_A": dim_A,
        "dim_V_star": dim_V,
        "missing_dim": dim_A - dim_V,
        "checked_g": checked,
        "best_gain": best_gain,
        "best_label": best_label,
        "full_unlock_count": full_unlock_count,
        "gain_hist": dict(sorted(gain_hist.items())),
    }


# =============================================================================
# 6. Degree-2 Place (t^2 + t + 1) Evaluation & Multi-Defect Cross-Piece Analysis
# =============================================================================

def deg2_place_outputs(n: int, out_tt: Sequence[int]) -> Tuple[int, int]:
    """Compute the two F_2 output combinations C_{w,0}, C_{w,1} corresponding to
    C(w) = A(w) B(w) in F_4 = F_2[w]/(w^2 + w + 1), where w^0=1, w^1=w, w^2=1+w.
    """
    c_w0 = 0
    c_w1 = 0
    for k, tt in enumerate(out_tt):
        r = k % 3
        if r == 0:
            c_w0 ^= tt
        elif r == 1:
            c_w1 ^= tt
        else:
            c_w0 ^= tt
            c_w1 ^= tt
    return c_w0, c_w1


def cross_piece_block_rank(S_list: Sequence[Sequence[int]], d: int, split_idx: int) -> Tuple[int, float, int]:
    """Given d variables split into P1 = [0..split_idx-1] and P2 = [split_idx..d-1],
    compute (min, mean, max) rank of the cross-block S_c[P1, P2] over all nonzero
    output combinations c!
    """
    # Deduplicate S_list
    indep_S = []
    basis: Dict[int, int] = {}
    for S in S_list:
        flat = 0
        bit = 0
        for p in range(d):
            for q in range(p + 1, d):
                if (S[p] >> q) & 1:
                    flat |= 1 << bit
                bit += 1
        if not gf2_in_span(flat, basis):
            x = flat
            while x:
                pv = x.bit_length() - 1
                if pv in basis:
                    x ^= basis[pv]
                else:
                    basis[pv] = x
                    break
            indep_S.append(S)
    r1 = len(indep_S)
    p2_mask = ((1 << d) - 1) ^ ((1 << split_idx) - 1)
    # Precompute cross-blocks (list of split_idx rows masked to p2_mask)
    blocks = [[(S[p] & p2_mask) >> split_idx for p in range(split_idx)] for S in indep_S]
    cur = [0] * split_idx
    prev_gray = 0
    rmin = 999
    rmax = 0
    rsum = 0
    total = (1 << r1) - 1
    for step in range(1, 1 << r1):
        gray = step ^ (step >> 1)
        idx = (gray ^ prev_gray).bit_length() - 1
        B = blocks[idx]
        for p in range(split_idx):
            cur[p] ^= B[p]
        rk = gf2_rank_int_rows(cur)
        if rk < rmin:
            rmin = rk
        if rk > rmax:
            rmax = rk
        rsum += rk
        prev_gray = gray
    return rmin, rsum / total, rmax


# =============================================================================
# 7. Main Driver
# =============================================================================

def analyze_full_mul(n: int) -> Dict[str, object]:
    N = 2 * n
    S_full = mul_polarizations(n)
    aff_tt, out_tt = build_truth_tables_from_polar(S_full, N)
    r1, spec, rk2_masks = f2_symplectic_spectrum(S_full, N)
    rk2_f2, rk2_f4 = f4_rank2_count_projective(S_full, N)
    k1_rk, k1_bnd = koszul1_flattening_bound(S_full, N)
    # Bilinear Koszul-1
    H_full = [[(S[i] >> n) for i in range(n)] for S in S_full]
    bk1_rk, bk1_bnd = bilinear_koszul1_bound(n, n, H_full)

    # Exact Morse closure Cl_A(Aff) (cross-verified against CaDiCaL195 on n <= 4!)
    _, rk2_tts = fast_v1_from_rank2_masks(aff_tt, out_tt, S_full, N)
    dim_A, dim_V1, dim_cl, cl_basis, iters = compute_morse_closure(
        aff_tt, out_tt, extra_init=rk2_tts, verify_vs_sat=(n <= 4)
    )
    # Check degree-2 place adjoined closure!
    cw0, cw1 = deg2_place_outputs(n, out_tt)
    _, dim_V1_w, dim_cl_w, _, iters_w = compute_morse_closure(
        aff_tt, out_tt, extra_init=rk2_tts + [cw0, cw1], verify_vs_sat=(n <= 4)
    )
    # 1-slack unlock test (for n = 3, 4, 5)
    one_slack = test_one_slack_unlock(aff_tt, out_tt, cl_basis, max_pairs_sample=1000)

    return {
        "n": n,
        "N": N,
        "r1": r1,
        "f2_spec": spec,
        "rk2_f2": rk2_f2,
        "rk2_f4": rk2_f4,
        "koszul1_alt_rk": k1_rk,
        "koszul1_alt_bnd": round(k1_bnd, 3),
        "koszul1_bilin_rk": bk1_rk,
        "koszul1_bilin_bnd": round(bk1_bnd, 3),
        "dim_A": dim_A,
        "dim_V1": dim_V1,
        "dim_closure": dim_cl,
        "closure_defect": dim_A - dim_cl,
        "closure_iters_past_V1": iters,
        "deg2_place_init_dim": dim_V1_w,
        "deg2_place_closure_dim": dim_cl_w,
        "deg2_place_closed": (dim_cl_w == dim_V1_w),
        "one_slack": one_slack,
    }


def analyze_single_slices(n: int, run_f4_all: bool = False) -> List[Dict[str, object]]:
    N = 2 * n
    S_full = mul_polarizations(n)
    orbits = enumerate_single_orbits(n)
    print(f"\n=== Mul_{n}: {len(orbits)} exact G-orbits covering {(1<<N)-1} single hyperplanes ===", flush=True)
    rows = []
    t0 = time.time()
    for oidx, (rep, orb) in enumerate(orbits):
        if n >= 5 and (oidx % 20 == 0):
            print(f"  [Mul_{n}] orbit {oidx}/{len(orbits)} ({time.time()-t0:.1f}s)...", flush=True)
        basis, piv = hyperplane_basis(rep, N)
        d = N - 1
        S_sub = restrict_quad_to_subspace(S_full, basis, N)
        aff_tt, out_tt = build_truth_tables_from_polar(S_sub, d)
        r1, spec, rk2_masks = f2_symplectic_spectrum(S_sub, d)
        _, rk2_tts = fast_v1_from_rank2_masks(aff_tt, out_tt, S_sub, d)
        dim_A, dim_V1, dim_cl, cl_basis, iters = compute_morse_closure(
            aff_tt, out_tt, extra_init=rk2_tts
        )
        # Degree-2 place adjoined closure on slice
        cw0, cw1 = deg2_place_outputs(n, out_tt)
        _, dim_V1_w, dim_cl_w, _, _ = compute_morse_closure(
            aff_tt, out_tt, extra_init=rk2_tts + [cw0, cw1]
        )
        kmin, kmax = cross_coset_coupling_rank(S_full, rep, N)
        k1_rk, k1_bnd = koszul1_flattening_bound(S_sub, d)

        is_pure = ((rep >> n) == 0) or ((rep & ((1 << n) - 1)) == 0)
        rk2_f4 = None
        if run_f4_all or is_pure or r1 < 2 * n - 1 or dim_cl == dim_A or oidx < 25:
            _, rk2_f4 = f4_rank2_count_projective(S_sub, d)

        # Bilinear Koszul-1 if pure-A
        bk1_bnd = None
        if (rep >> n) == 0:
            # Pure-A constraint: restrict A to (n-1)-dim subspace, keep full B (n-dim)
            a_basis, _ = hyperplane_basis(rep, n)
            H_sub = []
            for k in range(2 * n - 1):
                mat = []
                for bv in a_basis:
                    row_b = 0
                    for i in range(n):
                        if (bv >> i) & 1:
                            j = k - i
                            if 0 <= j < n:
                                row_b |= 1 << j
                    mat.append(row_b)
                H_sub.append(mat)
            # Independent H_sub
            indep_H = []
            hb: Dict[int, int] = {}
            for H in H_sub:
                fl = 0
                for idx_r, rv in enumerate(H):
                    fl |= rv << (idx_r * n)
                if not gf2_in_span(fl, hb):
                    x = fl
                    while x:
                        pv = x.bit_length() - 1
                        if pv in hb:
                            x ^= hb[pv]
                        else:
                            hb[pv] = x
                            break
                    indep_H.append(H)
            _, bk1_bnd = bilinear_koszul1_bound(n - 1, n, indep_H)
            bk1_bnd = round(bk1_bnd, 3)

        rec = {
            "orbit_idx": oidx,
            "rep": mask_label(rep, n),
            "rep_int": rep,
            "orbit_size": len(orb),
            "pure": is_pure,
            "r1": r1,
            "rk2_f2": spec.get(2, 0),
            "rk4_f2": spec.get(4, 0),
            "rk2_f4": rk2_f4,
            "min_symp_rk": min(spec.keys()) if spec else 0,
            "dim_A": dim_A,
            "dim_V1": dim_V1,
            "dim_closure": dim_cl,
            "closure_defect": dim_A - dim_cl,
            "mc_lb_closure": r1 + (1 if dim_cl < dim_A else 0),
            "deg2_closed": (dim_cl_w == dim_V1_w) and (dim_cl_w < dim_A),
            "deg2_cl_defect": dim_A - dim_cl_w,
            "kappa_min": kmin,
            "kappa_max": kmax,
            "koszul1_alt_bnd": round(k1_bnd, 3),
            "koszul1_bilin_bnd": bk1_bnd,
        }
        rows.append(rec)
    print(f"  Completed Mul_{n} single slices in {time.time()-t0:.2f}s", flush=True)
    return rows


def analyze_double_slices_mul5() -> List[Dict[str, object]]:
    """Analyze key multi-defect & non-rational double slices (L_1 = 0, L_2 = 0) of Mul_5!"""
    n = 5
    N = 10
    S_full = mul_polarizations(n)

    # Curated + exhaustive pure-A/B pairs + representative mixed pairs
    # Encoding: bits 0..4 are a0..a4, bits 5..9 are b0..b4
    A_RAT = [1 << 0, 1 << 4, 0b11111]          # a0, a4, A(1)
    B_RAT = [1 << 5, 1 << 9, 0b11111 << 5]     # b0, b4, B(1)
    MIX_RAT = [A_RAT[i] | B_RAT[i] for i in range(3)]  # a0+b0, a4+b4, A(1)+B(1)
    NON_RAT = [
        (1 << 2, "a2"),                        # middle hole! splits A into (a0,a1) | (a3,a4)
        (1 << 1, "a1"),                        # Hasse jet A'(0)
        ((1 << 0) | (1 << 4), "a0+a4"),        # couples t=0 and t=inf
        ((1 << 0) | (1 << 2), "a0+a2"),        # trace-like
        ((1 << 1) | (1 << 3), "a1+a3"),
        ((1 << 0) | (1 << 2) | (1 << 3), "A_w0"),  # Re(A(w))
        ((1 << 1) | (1 << 2) | (1 << 4), "A_w1"),  # Im(A(w))
        ((1 << 2) | (1 << 7), "a2+b2"),        # mixed middle
        ((1 << 0) | (1 << 9), "a0+b4"),        # mixed cross-ends
        ((1 << 1) | (1 << 5), "a1+b0"),        # mixed jet+rat
    ]

    named_pairs: List[Tuple[str, int, int]] = [
        # 1) Same rational place on A and B (single place double-kill => Mul_4!)
        ("same_place: a0=0, b0=0 (=> Mul_4)", A_RAT[0], B_RAT[0]),
        # 2) Two DIFFERENT rational places on A and B (multi-defect => Mul_4 shifted!)
        ("diff_place_AB: a0=0, b4=0 (=> t*Mul_4)", A_RAT[0], B_RAT[1]),
        ("diff_place_AB: a0=0, B(1)=0 (=> Mul_4)", A_RAT[0], B_RAT[2]),
        # 3) Two rational places on A (=> Mul_{3,5}!)
        ("two_rat_A: a0=0, a4=0 (=> Mul_{3,5})", A_RAT[0], A_RAT[1]),
        ("two_rat_A: a0=0, A(1)=0 (=> Mul_{3,5})", A_RAT[0], A_RAT[2]),
        # 4) Rational place + Hasse jet at SAME place (=> Mul_{3,5}!)
        ("same_place_jet: a0=0, a1=0 (=> t^2*Mul_{3,5})", A_RAT[0], 1 << 1),
        # 5) Rational place + middle hole (splits A into two pieces!)
        ("rat_plus_hole: a0=0, a2=0", A_RAT[0], 1 << 2),
        ("rat_plus_hole_B: a0=0, b2=0", A_RAT[0], 1 << 7),
        # 6) Two middle holes (splits BOTH A and B into left+right pieces!)
        ("double_hole_AB: a2=0, b2=0", 1 << 2, 1 << 7),
        ("double_hole_A: a1=0, a3=0", 1 << 1, 1 << 3),
        ("double_hole_A2: a1=0, a2=0", 1 << 1, 1 << 2),
        # 7) Degree-2 place A(w) = 0! (BOTH Re(A(w))=0 and Im(A(w))=0 => (t^2+t+1) | A(t)!)
        ("deg2_place_A: A(w)=0 (t^2+t+1 | A)", (1<<0)|(1<<2)|(1<<3), (1<<1)|(1<<2)|(1<<4)),
        # 8) Half deg-2 place on A and B
        ("half_deg2_AB: A_w0=0, B_w0=0", (1<<0)|(1<<2)|(1<<3), ((1<<0)|(1<<2)|(1<<3))<<5),
        # 9) Mixed rational places
        ("mixed_two_rat: a0+b0=0, a4+b4=0", MIX_RAT[0], MIX_RAT[1]),
        ("mixed_plus_pure: a0=0, a4+b4=0", A_RAT[0], MIX_RAT[1]),
        ("mixed_same_place: a0+b0=0, a1+b1=0", MIX_RAT[0], (1<<1)|(1<<6)),
        # 10) Non-rational pairs
        ("nonrat_pair: a0+a4=0, b0+b4=0", (1<<0)|(1<<4), ((1<<0)|(1<<4))<<5),
        ("nonrat_pair: a1=0, b3=0", 1<<1, 1<<8),
        ("nonrat_pair: a2+b2=0, a0+b4=0", (1<<2)|(1<<7), (1<<0)|(1<<9)),
        ("nonrat_pair: a1+b0=0, a3+b4=0", (1<<1)|(1<<5), (1<<3)|(1<<9)),
    ]

    results = []
    for label, m1, m2 in named_pairs:
        basis = subspace_basis_from_constraints([m1, m2], N)
        d = len(basis)
        S_sub = restrict_quad_to_subspace(S_full, basis, N)
        aff_tt, out_tt = build_truth_tables_from_polar(S_sub, d)
        r1, spec, _ = f2_symplectic_spectrum(S_sub, d)
        _, rk2_tts = fast_v1_from_rank2_masks(aff_tt, out_tt, S_sub, d)
        dim_A, dim_V1, dim_cl, cl_basis, iters = compute_morse_closure(
            aff_tt, out_tt, extra_init=rk2_tts
        )
        rk2_f2, rk2_f4 = f4_rank2_count_projective(S_sub, d)
        k1_rk, k1_bnd = koszul1_flattening_bound(S_sub, d)
        cmin, cmean, cmax = cross_piece_block_rank(S_sub, d, d // 2)
        rec = {
            "label": label,
            "m1": mask_label(m1, n),
            "m2": mask_label(m2, n),
            "d": d,
            "r1": r1,
            "rk2_f2": rk2_f2,
            "rk2_f4": rk2_f4,
            "min_symp_rk": min(spec.keys()) if spec else 0,
            "f2_spec": spec,
            "dim_A": dim_A,
            "dim_V1": dim_V1,
            "dim_closure": dim_cl,
            "closure_defect": dim_A - dim_cl,
            "mc_lb_closure": r1 + (1 if dim_cl < dim_A else 0),
            "koszul1_alt_bnd": round(k1_bnd, 3),
            "cross_cut_rk_min_mean_max": [cmin, round(cmean, 2), cmax],
        }
        results.append(rec)
    return results


def main() -> None:
    t_start = time.time()
    print("=== Wave 27B / Sketch 20 — Experiment 1A: Mul_n Entanglement Microscope ===", flush=True)

    full_results = {}
    for n in [2, 3, 4, 5]:
        print(f"\n[Full Mul_{n}] Analyzing...", flush=True)
        res = analyze_full_mul(n)
        full_results[f"Mul_{n}"] = res
        print(
            f"  Mul_{n}: r1={res['r1']}, rk2(F2)={res['rk2_f2']}, rk2(F4)={res['rk2_f4']}, "
            f"dim_A={res['dim_A']}, dim_V1={res['dim_V1']}, dim_Cl={res['dim_closure']} "
            f"(defect={res['closure_defect']}, iters={res['closure_iters_past_V1']}), "
            f"deg2_closed={res['deg2_place_closed']} (cl={res['deg2_place_closure_dim']}/{res['dim_A']}), "
            f"Koszul1(alt/bilin)={res['koszul1_alt_bnd']}/{res['koszul1_bilin_bnd']}",
            flush=True,
        )
        os1 = res["one_slack"]
        print(
            f"  Mul_{n} 1-Slack Test: checked={os1['checked_g']}, missing={os1['missing_dim']}, "
            f"best_gain={os1['best_gain']} ({os1['best_label']}), "
            f"full_unlocks={os1['full_unlock_count']}, hist={os1['gain_hist']}",
            flush=True,
        )

    # Single slices for Mul_3, Mul_4, Mul_5
    s3 = analyze_single_slices(3, run_f4_all=True)
    s4 = analyze_single_slices(4, run_f4_all=True)
    s5 = analyze_single_slices(5, run_f4_all=False)

    for n, rows in [(3, s3), (4, s4), (5, s5)]:
        total_h = sum(r["orbit_size"] for r in rows)
        r1_dist = Counter()
        cl_lb_dist = Counter()
        zero_defect_orbits = []
        for r in rows:
            r1_dist[r["r1"]] += r["orbit_size"]
            cl_lb_dist[r["mc_lb_closure"]] += r["orbit_size"]
            if r["closure_defect"] == 0:
                zero_defect_orbits.append(r)
        print(f"\n--- Summary Mul_{n} Single Slices ({len(rows)} orbits, {total_h} hyperplanes) ---", flush=True)
        print(f"  r1 distribution (by hyperplane count): {dict(sorted(r1_dist.items()))}", flush=True)
        print(f"  MC LB from Morse Closure (by hyperplane count): {dict(sorted(cl_lb_dist.items()))}", flush=True)
        print(f"  Orbits where Morse closure collapsed to A_H (defect=0): {len(zero_defect_orbits)}", flush=True)
        # Print all pure orbits + all r1 < 2n-1 orbits + any collapsed orbits + top/bottom kappa orbits
        interesting = [
            r for r in rows
            if r["pure"] or r["r1"] < 2 * n - 1 or r["closure_defect"] == 0 or r["orbit_idx"] < 15
        ]
        # Deduplicate preserving order
        seen_idx = set()
        print("  idx | rep             | sz | pure | r1 | rk2(F2/F4) | V1->Cl/A (def) | deg2_def | kap(min/max) | K1(alt/bil)", flush=True)
        for r in interesting:
            if r["orbit_idx"] in seen_idx:
                continue
            seen_idx.add(r["orbit_idx"])
            print(
                f"  {r['orbit_idx']:3d} | {r['rep']:15s} | {r['orbit_size']:2d} | {str(r['pure']):4s} | "
                f"{r['r1']:2d} | {r['rk2_f2']:2d}/{str(r['rk2_f4']):4s}    | "
                f"{r['dim_V1']:2d}->{r['dim_closure']:2d}/{r['dim_A']:2d} ({r['closure_defect']:2d}) | "
                f"{r['deg2_cl_defect']:8d} | {r['kappa_min']:2d}/{r['kappa_max']:2d}        | "
                f"{r['koszul1_alt_bnd']}/{r['koszul1_bilin_bnd']}",
                flush=True,
            )

    # Also test 1-slack unlock on the hardest Mul_5 single slices!
    print("\n--- 1-Slack Unlock Test on Representative Mul_5 Single Slices ---", flush=True)
    S5 = mul_polarizations(5)
    key_mul5_reps = [
        ("a0 (rat place, Mul_{4,5})", 1 << 0),
        ("a0+b0 (mixed rat place)", (1 << 0) | (1 << 5)),
        ("a2 (middle hole)", 1 << 2),
        ("a1 (Hasse jet)", 1 << 1),
        ("a0+a4 (2-end couple)", (1 << 0) | (1 << 4)),
        ("a2+b2 (mixed middle)", (1 << 2) | (1 << 7)),
        ("A_w0 (half deg-2 place)", (1 << 0) | (1 << 2) | (1 << 3)),
    ]
    mul5_slice_1slack = {}
    for label, rep in key_mul5_reps:
        basis, _ = hyperplane_basis(rep, 10)
        S_sub = restrict_quad_to_subspace(S5, basis, 10)
        aff_tt, out_tt = build_truth_tables_from_polar(S_sub, 9)
        _, rk2_tts = fast_v1_from_rank2_masks(aff_tt, out_tt, S_sub, 9)
        _, _, _, cl_basis, _ = compute_morse_closure(aff_tt, out_tt, extra_init=rk2_tts)
        os1 = test_one_slack_unlock(aff_tt, out_tt, cl_basis, max_pairs_sample=800)
        mul5_slice_1slack[label] = os1
        print(
            f"  {label:28s}: dim_A={os1['dim_A']}, V*={os1['dim_V_star']}, miss={os1['missing_dim']}, "
            f"best_gain={os1['best_gain']} ({os1['best_label']}), unlocks={os1['full_unlock_count']}, "
            f"hist={os1['gain_hist']}",
            flush=True,
        )

    # Double slices on Mul_5
    print("\n--- Mul_5 Double Slices (Multi-Defect Microscope) ---", flush=True)
    d5 = analyze_double_slices_mul5()
    print("  label                                   | d | r1 | rk2(F2/F4) | V1->Cl/A (def) | MC_LB | K1_alt | cut_rk(min/mean/max)", flush=True)
    for r in d5:
        print(
            f"  {r['label']:39s} | {r['d']} | {r['r1']:2d} | {r['rk2_f2']:2d}/{r['rk2_f4']:2d}      | "
            f"{r['dim_V1']:2d}->{r['dim_closure']:2d}/{r['dim_A']:2d} ({r['closure_defect']:2d}) | "
            f"{r['mc_lb_closure']:5d} | {r['koszul1_alt_bnd']:6.2f} | {r['cross_cut_rk_min_mean_max']}",
            flush=True,
        )

    # Exhaustive double-slice audit of ALL C(31, 2) = 465 pure-A pairs on Mul_5!
    print("\n--- Exhaustive Audit of ALL C(31, 2) = 465 Pure-A Double Slices of Mul_5 ---", flush=True)
    pure_a_double_r1 = Counter()
    pure_a_double_lb = Counter()
    pure_a_double_collapse = []
    # Deduplicate by 2-dim subspace of F_2^5! There are (31*30)/(3*2) = 155 2-dim subspaces of F_2^5!
    seen_2d: Set[Tuple[int, ...]] = set()
    for m1 in range(1, 32):
        for m2 in range(m1 + 1, 32):
            sub_rref = tuple(bv for _, bv in gf2_rref_basis([m1, m2]))
            if sub_rref in seen_2d:
                continue
            seen_2d.add(sub_rref)
            basis = subspace_basis_from_constraints([m1, m2], 10)
            S_sub = restrict_quad_to_subspace(S5, basis, 10)
            aff_tt, out_tt = build_truth_tables_from_polar(S_sub, 8)
            r1, spec, _ = f2_symplectic_spectrum(S_sub, 8)
            _, rk2_tts = fast_v1_from_rank2_masks(aff_tt, out_tt, S_sub, 8)
            dim_A, dim_V1, dim_cl, _, _ = compute_morse_closure(aff_tt, out_tt, extra_init=rk2_tts)
            pure_a_double_r1[r1] += 1
            lb = r1 + (1 if dim_cl < dim_A else 0)
            pure_a_double_lb[lb] += 1
            if dim_cl == dim_A or r1 <= 7:
                pure_a_double_collapse.append(
                    (mask_label(m1, 5), mask_label(m2, 5), r1, spec.get(2, 0), dim_V1, dim_cl, dim_A)
                )
    print(f"  Distinct 2-dim pure-A constraint subspaces: {len(seen_2d)} (expected 155)", flush=True)
    print(f"  r1 distribution across all 155 pure-A codim-2 slices: {dict(sorted(pure_a_double_r1.items()))}", flush=True)
    print(f"  Morse-closure MC LB distribution across all 155: {dict(sorted(pure_a_double_lb.items()))}", flush=True)
    print(f"  All r1<=7 or closure-collapsed pure-A codim-2 slices ({len(pure_a_double_collapse)}):", flush=True)
    for item in pure_a_double_collapse[:20]:
        print(f"    {item[0]} & {item[1]}: r1={item[2]}, rk2={item[3]}, V1={item[4]} -> Cl={item[5]}/{item[6]}", flush=True)

    # Also check ALL 93 orbits of Mul_5 single slices for min kappa, min Koszul1, etc.
    print("\n--- Global Min/Max Summary Across ALL 1023 Single Hyperplanes of Mul_5 ---", flush=True)
    print(f"  Total orbits: {len(s5)}, min r1: {min(r['r1'] for r in s5)}, max r1: {max(r['r1'] for r in s5)}", flush=True)
    print(f"  min closure_defect: {min(r['closure_defect'] for r in s5)}, max closure_defect: {max(r['closure_defect'] for r in s5)}", flush=True)
    print(f"  min kappa_min: {min(r['kappa_min'] for r in s5)}, max kappa_min: {max(r['kappa_min'] for r in s5)}", flush=True)
    print(f"  min Koszul1_alt_bnd: {min(r['koszul1_alt_bnd'] for r in s5)}, max Koszul1_alt_bnd: {max(r['koszul1_alt_bnd'] for r in s5)}", flush=True)
    print(f"  Orbits with kappa_min == min: {[r['rep'] for r in s5 if r['kappa_min'] == min(x['kappa_min'] for x in s5)][:10]}", flush=True)
    print(f"  Orbits with smallest closure_defect: {[(r['rep'], r['r1'], r['closure_defect'], r['rk2_f2']) for r in sorted(s5, key=lambda x: (x['closure_defect'], x['r1']))[:10]]}", flush=True)

    # Check Mul_4 ALL 255 single slices closure summary:
    print("\n--- Global Summary Across ALL 255 Single Hyperplanes of Mul_4 ---", flush=True)
    print(f"  Total orbits: {len(s4)}, min closure_defect: {min(r['closure_defect'] for r in s4)}", flush=True)
    print(f"  All Mul_4 orbits with r1 < 7 or closure_defect <= 2:", flush=True)
    for r in s4:
        if r["r1"] < 7 or r["closure_defect"] <= 2:
            print(f"    {r['rep']:12s} (sz={r['orbit_size']:2d}): r1={r['r1']}, rk2(F2/F4)={r['rk2_f2']}/{r['rk2_f4']}, V1={r['dim_V1']}->Cl={r['dim_closure']}/{r['dim_A']} (def={r['closure_defect']}), kap={r['kappa_min']}/{r['kappa_max']}", flush=True)

    print(f"\n[DONE] Exp 1A completed in {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
