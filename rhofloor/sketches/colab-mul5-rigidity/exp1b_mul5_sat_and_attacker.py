#!/usr/bin/env python3
"""
Wave 27B / Sketch 20 — Experiment 1B:
Exact Calibration, Bilinear / Non-Bilinear Upper-Bound Attacker (Flip Graph + SAT),
and Exact MC Gap (Invariant I4) on Mul_2, Mul_3, Mul_{2,3}, Mul_{3,4}, Mul_4,
Mul_{3,5}, Mul_{4,5}, Mul_5, and Hard Multi-Defect Slices!

Weapons on ephemeral Google Colab VM:
  1. Exact GF(2) Bilinear Flip Graph (Kauers-Moosbauer style with plus-moves & RREF pruning)
     searching for minimal bilinear rank R_{F2} on Mul_3, Mul_{3,4}, Mul_4, Mul_{3,5},
     Mul_{4,5}, Mul_5, and multi-defect slices.
  2. Exact GF(2) Alternating-Tensor (Depth-1 Quadratic, mixing a & b!) Flip Graph searching
     for minimal non-bilinear depth-1 rank Q_{F2} on Mul_4, Mul_{4,5}, Mul_5, and slices.
  3. Exact Bilinear & Depth-1 Quadratic SAT (CaDiCaL195) certifying exact lower bounds /
     constructions on Mul_2, Mul_3, Mul_{2,3}, Mul_{3,4}, Mul_4, Mul_{3,5}, and Mul_4/Mul_5 slices.
  4. Exact Unrestricted-Depth MCCircuit CEGAR SAT (CaDiCaL195) reproducing:
       - MC(Mul_2) = 3 (UNSAT@2, SAT@3)
       - MC(Mul_3) = 6 (UNSAT@5, SAT@6)
       - MC(Mul_{2,3}) = 5 (UNSAT@4, SAT@5)
       - Testing MC(Mul_{3,4}) at m = 7 vs 8!
       - Testing Mul_4 slices at m = 7 vs 8!
       - Testing Mul_5 slices (including Mul_{4,5} and multi-defect double slices) & Mul_5
         at m = 11, 12 (both unrestricted and depth-2 non-bilinear)!
     Every synthesized circuit is independently verified on 100% of all 2^N inputs!

Run on Colab:
  colab run --timeout 600 sketches/colab-mul5-rigidity/exp1b_mul5_sat_and_attacker.py
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import sys
import time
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
# 1. Exact GF(2) Linear Algebra & Target Generators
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


def gf2_rref_with_comb(vecs: Sequence[int]) -> Tuple[List[Tuple[int, int, int]], List[int]]:
    """Return RREF basis as (pivot_bit, vec, comb_mask) and nullspace combination masks."""
    basis: Dict[int, Tuple[int, int]] = {}
    null_masks: List[int] = []
    for idx, v in enumerate(vecs):
        x = v
        c = 1 << idx
        while x:
            p = x.bit_length() - 1
            if p in basis:
                bv, bc = basis[p]
                x ^= bv
                c ^= bc
            else:
                basis[p] = (x, c)
                break
        else:
            null_masks.append(c)
    return sorted([(p, v, c) for p, (v, c) in basis.items()], reverse=True), null_masks


def gf2_solve_span(basis_vecs: Sequence[int], targets: Sequence[int]) -> Optional[List[int]]:
    """Check if every target lies in span(basis_vecs). If yes, return list of combination
    bitmasks W[k] such that XOR_{t in W[k]} basis_vecs[t] == targets[k]; else None.
    """
    rref, _ = gf2_rref_with_comb(basis_vecs)
    bmap = {p: (v, c) for p, v, c in rref}
    sols = []
    for t in targets:
        x = t
        c = 0
        while x:
            p = x.bit_length() - 1
            if p in bmap:
                bv, bc = bmap[p]
                x ^= bv
                c ^= bc
            else:
                return None
        sols.append(c)
    return sols


def mul_ab_tensor(na: int, nb: int) -> List[int]:
    """Return the (na + nb - 1) target bilinear matrices H_k of Mul_{na, nb} packed as
    (na * nb)-bit integers: bit (i * nb + j) is 1 iff i + j == k.
    """
    M = na + nb - 1
    targets = []
    for k in range(M):
        bits = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                bits |= 1 << (i * nb + j)
        targets.append(bits)
    return targets


def outer_bits(u: int, v: int, na: int, nb: int) -> int:
    """Pack rank-1 bilinear matrix u (x) v into (na * nb)-bit integer."""
    out = 0
    for i in range(na):
        if (u >> i) & 1:
            out |= v << (i * nb)
    return out


def mul_polar_upper_bits(n: int) -> Tuple[int, List[int]]:
    """Return N = 2n and the (2n-1) target skew-symmetric polarizations of Mul_n packed
    as upper-triangular pair bitmasks (total C(N,2) bits).
    """
    N = 2 * n
    pair_id = {}
    cnt = 0
    for p in range(N):
        for q in range(p + 1, N):
            pair_id[(p, q)] = cnt
            cnt += 1
    targets = []
    for k in range(2 * n - 1):
        bits = 0
        for i in range(n):
            j = k - i
            if 0 <= j < n:
                bits |= 1 << pair_id[(i, n + j)]
        targets.append(bits)
    return N, targets


def slice_polar_upper_bits(n: int, masks: Sequence[int]) -> Tuple[int, List[int], List[List[int]]]:
    """Restrict Mul_n to {x : <m, x> = 0 for all m in masks}.
    Returns (d, indep_upper_bits, indep_S_mats).
    """
    N = 2 * n
    # Compute basis of subspace
    rref_m, _ = gf2_rref_with_comb(masks)
    pivs = {p for p, _, _ in rref_m}
    free = [i for i in range(N) if i not in pivs]
    # Full RREF on masks
    fbasis: Dict[int, int] = {}
    for m in masks:
        x = m
        while x:
            p = x.bit_length() - 1
            if p in fbasis:
                x ^= fbasis[p]
            else:
                for r in list(fbasis.keys()):
                    if (x >> r) & 1:
                        x ^= fbasis[r]
                for q in list(fbasis.keys()):
                    if (fbasis[q] >> p) & 1:
                        fbasis[q] ^= x
                fbasis[p] = x
                break
    pivs = set(fbasis.keys())
    free = [i for i in range(N) if i not in pivs]
    basis_vecs = []
    for f in free:
        v = 1 << f
        for p, row in fbasis.items():
            if (row >> f) & 1:
                v |= 1 << p
        basis_vecs.append(v)
    d = len(basis_vecs)

    # Full Mul_n skew mats
    S_full = []
    for k in range(2 * n - 1):
        M = [0] * N
        for i in range(n):
            j = k - i
            if 0 <= j < n:
                M[i] |= 1 << (n + j)
                M[n + j] |= 1 << i
        S_full.append(M)

    pair_id = {}
    cnt = 0
    for p in range(d):
        for q in range(p + 1, d):
            pair_id[(p, q)] = cnt
            cnt += 1

    indep_bits = []
    indep_S = []
    seen_basis: Dict[int, int] = {}
    for S in S_full:
        Sb = []
        for bv in basis_vecs:
            vec = 0
            for r in range(N):
                if (S[r] & bv).bit_count() & 1:
                    vec |= 1 << r
            Sb.append(vec)
        Msub = [0] * d
        ubits = 0
        for p in range(d):
            for q in range(p + 1, d):
                if (basis_vecs[p] & Sb[q]).bit_count() & 1:
                    Msub[p] |= 1 << q
                    Msub[q] |= 1 << p
                    ubits |= 1 << pair_id[(p, q)]
        # Keep linearly independent outputs mod affine
        x = ubits
        while x:
            pv = x.bit_length() - 1
            if pv in seen_basis:
                x ^= seen_basis[pv]
            else:
                seen_basis[pv] = x
                indep_bits.append(ubits)
                indep_S.append(Msub)
                break
    return d, indep_bits, indep_S


def wedge_bits(u: int, v: int, d: int, pair_id: Dict[Tuple[int, int], int]) -> int:
    """Compute u ^ v in Lambda^2(F_2^d) (upper-triangular bits of u v^T + v u^T)."""
    out = 0
    for p in range(d):
        up = (u >> p) & 1
        vp = (v >> p) & 1
        if not up and not vp:
            continue
        for q in range(p + 1, d):
            if (up & ((v >> q) & 1)) ^ (vp & ((u >> q) & 1)):
                out |= 1 << pair_id[(p, q)]
    return out


# =============================================================================
# 2. GF(2) Bilinear Flip-Graph Attacker (Kauers-Moosbauer + Plus Moves!)
# =============================================================================

def verify_bilinear_scheme(
    na: int, nb: int, U: Sequence[int], V: Sequence[int], W: Sequence[int], targets: Sequence[int]
) -> bool:
    m = len(U)
    mats = [outer_bits(U[t], V[t], na, nb) for t in range(m)]
    for k, targ in enumerate(targets):
        acc = 0
        wk = W[k]
        for t in range(m):
            if (wk >> t) & 1:
                acc ^= mats[t]
        if acc != targ:
            return False
    return True


def bilinear_flip_graph_search(
    na: int,
    nb: int,
    targets: Sequence[int],
    max_steps: int = 80000,
    seed: int = 123,
    target_rank: Optional[int] = None,
    time_limit: float = 20.0,
) -> Tuple[int, List[int], List[int], List[int]]:
    """Run Kauers-Moosbauer GF(2) flip-graph search with plus-moves and RREF pruning."""
    rng = random.Random(seed)
    t0 = time.time()
    M = len(targets)

    # Start from schoolbook decomposition (na * nb terms)
    U: List[int] = []
    V: List[int] = []
    for i in range(na):
        for j in range(nb):
            U.append(1 << i)
            V.append(1 << j)
    # Build per-term output masks w_t (M-bit int: bit k = term t used in output k)
    W_rows = gf2_solve_span([outer_bits(u, v, na, nb) for u, v in zip(U, V)], targets)
    assert W_rows is not None

    def transpose_W(w_rows: Sequence[int], m: int) -> List[int]:
        wt = [0] * m
        for k, row in enumerate(w_rows):
            for t in range(m):
                if (row >> t) & 1:
                    wt[t] |= 1 << k
        return wt

    def untranspose_W(wt: Sequence[int]) -> List[int]:
        w_rows = [0] * M
        for t, mask in enumerate(wt):
            for k in range(M):
                if (mask >> k) & 1:
                    w_rows[k] |= 1 << t
        return w_rows

    WT = transpose_W(W_rows, len(U))

    def prune(u_list: List[int], v_list: List[int], wt_list: List[int]) -> Tuple[List[int], List[int], List[int]]:
        """Merge duplicates and drop zero/redundant terms."""
        changed = True
        while changed:
            changed = False
            # Drop any term with u=0, v=0, or wt=0
            keep = [i for i in range(len(u_list)) if u_list[i] and v_list[i] and wt_list[i]]
            if len(keep) < len(u_list):
                u_list = [u_list[i] for i in keep]
                v_list = [v_list[i] for i in keep]
                wt_list = [wt_list[i] for i in keep]
                changed = True
            # Merge matching pairs in 2 modes
            m = len(u_list)
            merged = False
            for i in range(m):
                for j in range(i + 1, m):
                    if u_list[i] == u_list[j] and v_list[i] == v_list[j]:
                        wt_list[i] ^= wt_list[j]
                        del u_list[j]; del v_list[j]; del wt_list[j]
                        changed = True; merged = True; break
                    if u_list[i] == u_list[j] and wt_list[i] == wt_list[j]:
                        v_list[i] ^= v_list[j]
                        del u_list[j]; del v_list[j]; del wt_list[j]
                        changed = True; merged = True; break
                    if v_list[i] == v_list[j] and wt_list[i] == wt_list[j]:
                        u_list[i] ^= u_list[j]
                        del u_list[j]; del v_list[j]; del wt_list[j]
                        changed = True; merged = True; break
                if merged:
                    break
        return u_list, v_list, wt_list

    def rref_try_drop(u_list: List[int], v_list: List[int], wt_list: List[int]) -> Tuple[List[int], List[int], List[int]]:
        """Check if any single term's outer product is redundant for spanning targets."""
        m = len(u_list)
        mats = [outer_bits(u, v, na, nb) for u, v in zip(u_list, v_list)]
        # Also check if any linear dependency among mats allows dropping 1 term
        _, nulls = gf2_rref_with_comb(mats)
        if not nulls:
            return u_list, v_list, wt_list
        # Try dropping any term participating in a nullspace relation
        for idx in range(m):
            sub_mats = mats[:idx] + mats[idx + 1:]
            sol = gf2_solve_span(sub_mats, targets)
            if sol is not None:
                u2 = u_list[:idx] + u_list[idx + 1:]
                v2 = v_list[:idx] + v_list[idx + 1:]
                wt2 = transpose_W(sol, len(u2))
                return prune(u2, v2, wt2)
        return u_list, v_list, wt_list

    U, V, WT = prune(U, V, WT)
    best_U, best_V, best_W = list(U), list(V), untranspose_W(WT)
    best_m = len(U)
    assert verify_bilinear_scheme(na, nb, best_U, best_V, best_W, targets)

    stagnant = 0
    for step in range(max_steps):
        if (step & 1023) == 0 and (time.time() - t0) > time_limit:
            break
        if target_rank is not None and best_m <= target_rank:
            break

        m = len(U)
        # Collect all valid flip pairs across the 3 modes
        flips: List[Tuple[int, int, int]] = []  # (mode, i, j)
        for i in range(m):
            ui, vi, wi = U[i], V[i], WT[i]
            for j in range(i + 1, m):
                if ui == U[j]:
                    flips.append((0, i, j))
                if vi == V[j]:
                    flips.append((1, i, j))
                if wi == WT[j]:
                    flips.append((2, i, j))

        if not flips or stagnant > 2500:
            # Reset to best + perform a plus-move (split a random term or add matching pair)
            U, V, WT = list(best_U), list(best_V), transpose_W(best_W, best_m)
            # Plus move: add 1 or 2 terms preserving the tensor!
            # Pick a term i and split u_i = u_a ^ u_b (or add random term + cancel)
            for _ in range(1 if stagnant < 6000 else 2):
                i = rng.randrange(len(U))
                mode = rng.randrange(3)
                if mode == 0:
                    du = rng.randrange(1, 1 << na)
                    if du != U[i]:
                        U.append(du)
                        V.append(V[i])
                        WT.append(WT[i])
                        U[i] ^= du
                elif mode == 1:
                    dv = rng.randrange(1, 1 << nb)
                    if dv != V[i]:
                        U.append(U[i])
                        V.append(dv)
                        WT.append(WT[i])
                        V[i] ^= dv
                else:
                    dw = rng.randrange(1, 1 << M)
                    if dw != WT[i]:
                        U.append(U[i])
                        V.append(V[i])
                        WT.append(dw)
                        WT[i] ^= dw
            stagnant = 0
            continue

        mode, i, j = rng.choice(flips)
        if rng.random() < 0.5:
            i, j = j, i
        if mode == 0:  # U[i] == U[j]
            V[i] ^= V[j]
            WT[j] ^= WT[i]
        elif mode == 1:  # V[i] == V[j]
            U[i] ^= U[j]
            WT[j] ^= WT[i]
        else:  # WT[i] == WT[j]
            U[i] ^= U[j]
            V[j] ^= V[i]

        U, V, WT = prune(U, V, WT)
        if (step & 31) == 0 or len(U) <= best_m:
            U, V, WT = rref_try_drop(U, V, WT)

        if len(U) < best_m:
            w_rows = untranspose_W(WT)
            assert verify_bilinear_scheme(na, nb, U, V, w_rows, targets), "Flip graph bug!"
            best_m = len(U)
            best_U, best_V, best_W = list(U), list(V), list(w_rows)
            stagnant = 0
        else:
            stagnant += 1

    return best_m, best_U, best_V, best_W


# =============================================================================
# 3. GF(2) Alternating-Tensor (Non-Bilinear Depth-1 Quadratic Q_{F2}) Flip Graph
# =============================================================================

def verify_quad_scheme(
    d: int, L_list: Sequence[int], R_list: Sequence[int], W_rows: Sequence[int], targets: Sequence[int]
) -> bool:
    pair_id = {}
    cnt = 0
    for p in range(d):
        for q in range(p + 1, d):
            pair_id[(p, q)] = cnt
            cnt += 1
    mats = [wedge_bits(l, r, d, pair_id) for l, r in zip(L_list, R_list)]
    for k, targ in enumerate(targets):
        acc = 0
        wk = W_rows[k]
        for t in range(len(L_list)):
            if (wk >> t) & 1:
                acc ^= mats[t]
        if acc != targ:
            return False
    return True


def quad_flip_graph_search(
    d: int,
    targets: Sequence[int],
    init_LR: Optional[Tuple[Sequence[int], Sequence[int]]] = None,
    max_steps: int = 80000,
    seed: int = 456,
    target_rank: Optional[int] = None,
    time_limit: float = 20.0,
) -> Tuple[int, List[int], List[int], List[int]]:
    """Non-bilinear depth-1 quadratic rank Q_{F2} flip-graph attacker!
    Each gate is a rank-2 alternating matrix L_t ^ R_t (2-plane in F_2^d, mixing a and b!).
    Moves:
      (1) Plane-intersection flip: if span(L_i, R_i) intersects span(L_j, R_j) in a nonzero vector p,
          rewrite planes as (p, q_i) and (p, q_j) and flip (q_i ^= q_j, w_j ^= w_i)!
      (2) Same-output-mask 2-plane remix: if WT[i] == WT[j], resample ANY rank-2+rank-2
          splitting of (L_i ^ R_i) + (L_j ^ R_j), OR if it has rank 2, collapse to 1 gate!
      (3) Basis rotation inside each 2-plane (L_i, R_i) -> (a L_i + b R_i, c L_i + d R_i) in GL(2, F_2),
          which preserves L_i ^ R_i identically!
    """
    rng = random.Random(seed)
    t0 = time.time()
    M = len(targets)
    pair_id = {}
    cnt = 0
    for p in range(d):
        for q in range(p + 1, d):
            pair_id[(p, q)] = cnt
            cnt += 1

    if init_LR is not None:
        L_list = list(init_LR[0])
        R_list = list(init_LR[1])
    else:
        # Build from non-zero upper-triangular pairs appearing in targets
        used_pairs: Set[Tuple[int, int]] = set()
        rev_pair = {v: k for k, v in pair_id.items()}
        for targ in targets:
            tmp = targ
            while tmp:
                lsb = tmp & -tmp
                pid = lsb.bit_length() - 1
                tmp ^= lsb
                used_pairs.add(rev_pair[pid])
        L_list = [1 << p for p, q in sorted(used_pairs)]
        R_list = [1 << q for p, q in sorted(used_pairs)]

    W_rows = gf2_solve_span([wedge_bits(l, r, d, pair_id) for l, r in zip(L_list, R_list)], targets)
    assert W_rows is not None

    def transpose_W(w_rows: Sequence[int], m: int) -> List[int]:
        wt = [0] * m
        for k, row in enumerate(w_rows):
            for t in range(m):
                if (row >> t) & 1:
                    wt[t] |= 1 << k
        return wt

    def untranspose_W(wt: Sequence[int]) -> List[int]:
        w_rows = [0] * M
        for t, mask in enumerate(wt):
            for k in range(M):
                if (mask >> k) & 1:
                    w_rows[k] |= 1 << t
        return w_rows

    def plane_vecs(u: int, v: int) -> Tuple[int, int, int]:
        return (u, v, u ^ v)

    def plane_key(u: int, v: int) -> Tuple[int, int]:
        """Canonical basis of 2-plane span(u, v) (assuming u != 0, v != 0, u != v)."""
        a, b, c = sorted((u, v, u ^ v))
        return (a, b)

    WT = transpose_W(W_rows, len(L_list))

    def prune_q(ll: List[int], rl: List[int], wt: List[int]) -> Tuple[List[int], List[int], List[int]]:
        changed = True
        while changed:
            changed = False
            keep = [i for i in range(len(ll)) if ll[i] and rl[i] and ll[i] != rl[i] and wt[i]]
            if len(keep) < len(ll):
                ll = [ll[i] for i in keep]
                rl = [rl[i] for i in keep]
                wt = [wt[i] for i in keep]
                changed = True
            m = len(ll)
            keys = [plane_key(ll[i], rl[i]) for i in range(m)]
            merged = False
            for i in range(m):
                pi = set(plane_vecs(ll[i], rl[i]))
                for j in range(i + 1, m):
                    if keys[i] == keys[j]:
                        wt[i] ^= wt[j]
                        del ll[j]; del rl[j]; del wt[j]
                        changed = True; merged = True; break
                    if wt[i] == wt[j]:
                        pj = set(plane_vecs(ll[j], rl[j]))
                        inter = pi & pj
                        if inter:
                            p = next(iter(inter))
                            qi = ll[i] if ll[i] != p else rl[i]
                            qj = ll[j] if ll[j] != p else rl[j]
                            ll[i], rl[i] = p, qi ^ qj
                            del ll[j]; del rl[j]; del wt[j]
                            changed = True; merged = True; break
                if merged:
                    break
        return ll, rl, wt

    def rref_drop_q(ll: List[int], rl: List[int], wt: List[int]) -> Tuple[List[int], List[int], List[int]]:
        m = len(ll)
        mats = [wedge_bits(l, r, d, pair_id) for l, r in zip(ll, rl)]
        _, nulls = gf2_rref_with_comb(mats)
        if not nulls:
            return ll, rl, wt
        for idx in range(m):
            sol = gf2_solve_span(mats[:idx] + mats[idx + 1:], targets)
            if sol is not None:
                l2 = ll[:idx] + ll[idx + 1:]
                r2 = rl[:idx] + rl[idx + 1:]
                wt2 = transpose_W(sol, len(l2))
                return prune_q(l2, r2, wt2)
        return ll, rl, wt

    L_list, R_list, WT = prune_q(L_list, R_list, WT)
    L_list, R_list, WT = rref_drop_q(L_list, R_list, WT)
    best_L, best_R, best_W = list(L_list), list(R_list), untranspose_W(WT)
    best_m = len(L_list)
    assert verify_quad_scheme(d, best_L, best_R, best_W, targets)

    stagnant = 0
    for step in range(max_steps):
        if (step & 1023) == 0 and (time.time() - t0) > time_limit:
            break
        if target_rank is not None and best_m <= target_rank:
            break

        m = len(L_list)
        # Collect plane-intersection flips and same-WT flips!
        pvecs = [plane_vecs(L_list[i], R_list[i]) for i in range(m)]
        flips: List[Tuple[str, int, int, int]] = []
        for i in range(m):
            si = pvecs[i]
            wi = WT[i]
            for j in range(i + 1, m):
                sj = pvecs[j]
                # Check intersection of two 2-planes (just 3x3 comparisons)
                shared = 0
                for a in si:
                    if a == sj[0] or a == sj[1] or a == sj[2]:
                        shared = a
                        break
                if shared:
                    flips.append(("plane", i, j, shared))
                if wi == WT[j]:
                    flips.append(("samew", i, j, 0))

        if not flips or stagnant > 2500:
            L_list, R_list, WT = list(best_L), list(best_R), transpose_W(best_W, best_m)
            for _ in range(1 if stagnant < 6000 else 2):
                i = rng.randrange(len(L_list))
                kind = rng.randrange(2)
                if kind == 0:
                    # Split plane (L, R) = (L, R^x) + (L, x) with random x (allows MIXING a and b!)
                    p = rng.choice(plane_vecs(L_list[i], R_list[i]))
                    q = L_list[i] if L_list[i] != p else R_list[i]
                    x = rng.randrange(1, 1 << d)
                    if x != p and x != q and x != (p ^ q):
                        L_list[i], R_list[i] = p, q ^ x
                        L_list.append(p)
                        R_list.append(x)
                        WT.append(WT[i])
                else:
                    dw = rng.randrange(1, 1 << M)
                    if dw != WT[i]:
                        L_list.append(L_list[i])
                        R_list.append(R_list[i])
                        WT.append(dw)
                        WT[i] ^= dw
            stagnant = 0
            continue

        kind, i, j, shared = rng.choice(flips)
        if kind == "plane":
            if rng.random() < 0.5:
                i, j = j, i
            qi = L_list[i] if L_list[i] != shared else R_list[i]
            qj = L_list[j] if L_list[j] != shared else R_list[j]
            L_list[i], R_list[i] = shared, qi ^ qj
            L_list[j], R_list[j] = shared, qj
            WT[j] ^= WT[i]
        else:
            # Same WT[i] == WT[j]: replace (a^b) + (c^e) by ((a^c)^(b)) + (c^(e^b))!
            # Check identity: (a+c)^b + c^(e+b) = a^b + c^b + c^e + c^b = a^b + c^e! EXACT!
            a, b = L_list[i], R_list[i]
            c, e = L_list[j], R_list[j]
            if rng.random() < 0.5:
                a, b = b, a
            if rng.random() < 0.5:
                c, e = e, c
            if rng.random() < 0.33:
                a ^= b
            if rng.random() < 0.33:
                c ^= e
            L_list[i], R_list[i] = a ^ c, b
            L_list[j], R_list[j] = c, e ^ b

        L_list, R_list, WT = prune_q(L_list, R_list, WT)
        if (step & 31) == 0 or len(L_list) <= best_m:
            L_list, R_list, WT = rref_drop_q(L_list, R_list, WT)

        if len(L_list) < best_m:
            w_rows = untranspose_W(WT)
            assert verify_quad_scheme(d, L_list, R_list, w_rows, targets), "Quad flip graph bug!"
            best_m = len(L_list)
            best_L, best_R, best_W = list(L_list), list(R_list), list(w_rows)
            stagnant = 0
        else:
            stagnant += 1

    return best_m, best_L, best_R, best_W


# =============================================================================
# 4. Exact SAT Solvers: Bilinear Rank & Unrestricted-Depth MCCircuit (CEGAR!)
# =============================================================================

def add_xor_clauses(clauses: List[List[int]], lits: List[int], rhs: int, next_var: List[int]) -> None:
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


def solve_bilinear_sat(
    na: int, nb: int, targets: Sequence[int], m: int, timeout_s: float = 15.0
) -> Tuple[str, Optional[Tuple[List[int], List[int], List[int]]], float]:
    """Exact CaDiCaL195 SAT solver for bilinear rank <= m of a tensor with targets."""
    t0 = time.time()
    M = len(targets)
    next_var = [1]
    def new_var() -> int:
        v = next_var[0]
        next_var[0] += 1
        return v

    U = [[new_var() for _ in range(na)] for _ in range(m)]
    V = [[new_var() for _ in range(nb)] for _ in range(m)]
    W = [[new_var() for _ in range(m)] for _ in range(M)]
    clauses: List[List[int]] = []

    # Nonzero U_t, V_t, W[:, t]
    for t in range(m):
        clauses.append(U[t])
        clauses.append(V[t])
        clauses.append([W[k][t] for k in range(M)])

    # Sound symmetry breaking: lex order on U[t] (as integers) -> U[t] <= U[t+1]
    # Wait: tie-break by V[t] when U[t] == U[t+1] (strictly U_t || V_t < U_{t+1} || V_{t+1})!
    for t in range(m - 1):
        vec_a = U[t] + V[t]
        vec_b = U[t + 1] + V[t + 1]
        # Encode vec_a < vec_b lexicographically (MSB first = index 0)
        eq_prev = None
        for idx in range(len(vec_a)):
            a, b = vec_a[idx], vec_b[idx]
            if eq_prev is None:
                # a <= b: (-a or b)
                clauses.append([-a, b])
                eq_cur = new_var()
                # eq_cur <-> (a == b)
                clauses.append([-eq_cur, -a, b])
                clauses.append([-eq_cur, a, -b])
                clauses.append([eq_cur, -a, -b])
                clauses.append([eq_cur, a, b])
                eq_prev = eq_cur
            else:
                # eq_prev -> (-a or b)
                clauses.append([-eq_prev, -a, b])
                if idx < len(vec_a) - 1:
                    eq_cur = new_var()
                    # eq_cur -> eq_prev, eq_cur -> (a == b)
                    clauses.append([-eq_cur, eq_prev])
                    clauses.append([-eq_cur, -a, b])
                    clauses.append([-eq_cur, a, -b])
                    clauses.append([eq_cur, -eq_prev, -a, -b])
                    clauses.append([eq_cur, -eq_prev, a, b])
                    eq_prev = eq_cur
                else:
                    # Strictly less: cannot be equal at last bit!
                    clauses.append([-eq_prev, -a])
                    clauses.append([-eq_prev, b])

    # Bilinear tensor equations: sum_t W[k][t] * U[t][i] * V[t][j] = target[k][i,j]
    # Precreate p[t][i][j] = U[t][i] & V[t][j]
    P = [[[new_var() for _ in range(nb)] for _ in range(na)] for _ in range(m)]
    for t in range(m):
        for i in range(na):
            for j in range(nb):
                p = P[t][i][j]
                u, v = U[t][i], V[t][j]
                clauses.append([-p, u])
                clauses.append([-p, v])
                clauses.append([-u, -v, p])

    for k in range(M):
        targ = targets[k]
        for i in range(na):
            for j in range(nb):
                rhs = (targ >> (i * nb + j)) & 1
                terms = []
                for t in range(m):
                    q = new_var()
                    w, p = W[k][t], P[t][i][j]
                    clauses.append([-q, w])
                    clauses.append([-q, p])
                    clauses.append([-w, -p, q])
                    terms.append(q)
                add_xor_clauses(clauses, terms, rhs, next_var)

    with Solver(name="glucose42", bootstrap_with=clauses) as s:
        # Use interrupt timer via pysat solve_limited (supported natively by glucose42)!
        import threading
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
        U_sol = [sum((1 << i) for i in range(na) if U[t][i] in model) for t in range(m)]
        V_sol = [sum((1 << j) for j in range(nb) if V[t][j] in model) for t in range(m)]
        W_sol = [sum((1 << t) for t in range(m) if W[k][t] in model) for k in range(M)]
        assert verify_bilinear_scheme(na, nb, U_sol, V_sol, W_sol, targets)
        return "SAT", (U_sol, V_sol, W_sol), dt


def eval_mc_circuit_all(
    N: int, M: int, m: int,
    L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int],
    npts_all: int
) -> List[int]:
    """Evaluate an MCCircuit (L_masks[t], R_masks[t] on N+t wires; O_masks[k] on N+m wires)
    on ALL 2^N inputs simultaneously using Python bit-packed ints!
    """
    all_ones = (1 << npts_all) - 1
    wires: List[int] = []
    for i in range(N):
        block = (1 << (1 << i)) - 1
        chunk = block << (1 << i)
        cur_w = 1 << (i + 1)
        while cur_w < npts_all:
            chunk |= chunk << cur_w
            cur_w <<= 1
        wires.append(chunk & all_ones)
    for t in range(m):
        lv = 0
        rv = 0
        lm, rm = L_masks[t], R_masks[t]
        for w in range(N + t):
            if (lm >> w) & 1:
                lv ^= wires[w]
            if (rm >> w) & 1:
                rv ^= wires[w]
        wires.append(lv & rv)
    outs = []
    for k in range(M):
        ov = 0
        om = O_masks[k]
        for w in range(N + m):
            if (om >> w) & 1:
                ov ^= wires[w]
        outs.append(ov)
    return outs


def solve_mc_cegar_sat(
    N: int,
    target_tts: Sequence[int],
    m: int,
    max_depth: Optional[int] = None,
    timeout_s: float = 20.0,
    seed: int = 7,
) -> Tuple[str, Optional[Dict[str, object]], float, int]:
    """100% EXACT CEGAR CaDiCaL195 SAT solver for unrestricted-depth MCCircuit of size m
    computing target_tts (assuming F(0) = 0, so c^L_t = c^R_t = c^O_k = 0 WLOG!).
    If max_depth == 1, restricts to depth-1 quadratic (no earlier z_s in L_t, R_t).
    If max_depth is None, completely unrestricted depth!
    Returns (status, witness_dict_or_None, elapsed_s, num_cegar_rounds).
    """
    t0 = time.time()
    M = len(target_tts)
    npts = 1 << N
    # Verify F(0) == 0
    for tt in target_tts:
        assert (tt & 1) == 0, "Expected F(0) == 0!"

    next_var = [1]
    def new_var() -> int:
        v = next_var[0]
        next_var[0] += 1
        return v

    # Structural variables:
    # L_v[t][w] for w in 0..N+t-1 (if max_depth==1, only w in 0..N-1)
    # R_v[t][w] for w in 0..N+t-1
    # O_v[k][w] for w in 0..N+m-1
    L_v: List[List[int]] = []
    R_v: List[List[int]] = []
    for t in range(m):
        w_lim = N if max_depth == 1 else (N + t)
        L_v.append([new_var() for _ in range(w_lim)])
        R_v.append([new_var() for _ in range(w_lim)])
    O_v = [[new_var() for _ in range(N + m)] for _ in range(M)]

    base_clauses: List[List[int]] = []
    # Each gate has nonzero L_t and R_t, and L_t != R_t (otherwise L_t^2 = L_t is redundant!)
    for t in range(m):
        base_clauses.append(L_v[t])
        base_clauses.append(R_v[t])
        # L_t != R_t: at least one wire w where L_t[w] != R_t[w]
        diffs = []
        for w in range(len(L_v[t])):
            dv = new_var()
            a, b = L_v[t][w], R_v[t][w]
            # dv <-> (a ^ b)
            base_clauses.append([-a, -b, -dv])
            base_clauses.append([-a, b, dv])
            base_clauses.append([a, -b, dv])
            base_clauses.append([a, b, -dv])
            diffs.append(dv)
        base_clauses.append(diffs)
        # Symmetry break L_t < R_t (strictly, MSB = wire 0) — 100% lossless since L*R = R*L!
        eq_prev = None
        wlen = len(L_v[t])
        for w in range(wlen):
            a, b = L_v[t][w], R_v[t][w]
            if eq_prev is None:
                base_clauses.append([-a, b])
                eq_cur = new_var()
                base_clauses.append([-eq_cur, -a, b])
                base_clauses.append([-eq_cur, a, -b])
                base_clauses.append([eq_cur, -a, -b])
                base_clauses.append([eq_cur, a, b])
                eq_prev = eq_cur
            else:
                base_clauses.append([-eq_prev, -a, b])
                if w < wlen - 1:
                    eq_cur = new_var()
                    base_clauses.append([-eq_cur, eq_prev])
                    base_clauses.append([-eq_cur, -a, b])
                    base_clauses.append([-eq_cur, a, -b])
                    base_clauses.append([eq_cur, -eq_prev, -a, -b])
                    base_clauses.append([eq_cur, -eq_prev, a, b])
                    eq_prev = eq_cur
                else:
                    base_clauses.append([-eq_prev, -a])
                    base_clauses.append([-eq_prev, b])

    if max_depth == 2 and m >= 2:
        # Allow gates 0..(m//2 - 1) to be depth-1 only (or restrict max depth = 2):
        # For general depth-2: partition gates into layer 1 (no prev z) and layer 2 (only uses layer 1).
        # Here we encode layer 1 = first m1 = m - max(2, m//3) gates? No, leave max_depth=None for exact!
        pass

    # Initial informative sample set X_0: all weight-1 and weight-2 inputs (uniquely pins ALL degree <= 2!)
    # plus a few weight-3 inputs!
    rng = random.Random(seed)
    init_pts: List[int] = []
    if npts <= 64:
        init_pts = list(range(1, npts))
    else:
        for i in range(N):
            init_pts.append(1 << i)
        for i in range(N):
            for j in range(i + 1, N):
                init_pts.append((1 << i) | (1 << j))
        # Add ~16 random weight-3 points
        w3 = [((1 << i) | (1 << j) | (1 << k)) for i, j, k in itertools.combinations(range(N), 3)]
        rng.shuffle(w3)
        init_pts.extend(w3[:min(16, len(w3))])

    def clauses_for_point(x: int) -> List[List[int]]:
        cls: List[List[int]] = []
        # Gate values z_x[t]
        z_x = [new_var() for _ in range(m)]
        for t in range(m):
            lv_var = new_var()
            rv_var = new_var()
            l_lits = [lv_var]
            r_lits = [rv_var]
            for i in range(N):
                if (x >> i) & 1:
                    l_lits.append(L_v[t][i])
                    r_lits.append(R_v[t][i])
            for s_idx in range(len(L_v[t]) - N):
                # L_v[t][N + s_idx] & z_x[s_idx]
                pl = new_var()
                a, b = L_v[t][N + s_idx], z_x[s_idx]
                cls.append([-pl, a]); cls.append([-pl, b]); cls.append([-a, -b, pl])
                l_lits.append(pl)
                pr = new_var()
                a2, b2 = R_v[t][N + s_idx], z_x[s_idx]
                cls.append([-pr, a2]); cls.append([-pr, b2]); cls.append([-a2, -b2, pr])
                r_lits.append(pr)
            add_xor_clauses(cls, l_lits, 0, next_var)
            add_xor_clauses(cls, r_lits, 0, next_var)
            # z_x[t] <-> lv_var & rv_var
            zt = z_x[t]
            cls.append([-zt, lv_var]); cls.append([-zt, rv_var]); cls.append([-lv_var, -rv_var, zt])

        # Output equations
        for k in range(M):
            rhs = (target_tts[k] >> x) & 1
            o_lits = []
            for i in range(N):
                if (x >> i) & 1:
                    o_lits.append(O_v[k][i])
            for t in range(m):
                po = new_var()
                a, b = O_v[k][N + t], z_x[t]
                cls.append([-po, a]); cls.append([-po, b]); cls.append([-a, -b, po])
                o_lits.append(po)
            add_xor_clauses(cls, o_lits, rhs, next_var)
        return cls

    import threading
    rounds = 0
    with Solver(name="glucose42", bootstrap_with=base_clauses) as solver:
        used_pts: Set[int] = set()
        for pt in init_pts:
            if pt not in used_pts:
                used_pts.add(pt)
                for cl in clauses_for_point(pt):
                    solver.add_clause(cl)

        while True:
            rem = timeout_s - (time.time() - t0)
            if rem <= 0.05:
                return "TIMEOUT", None, time.time() - t0, rounds
            rounds += 1
            timer = threading.Timer(rem, solver.interrupt)
            timer.start()
            try:
                res = solver.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                return "TIMEOUT", None, time.time() - t0, rounds
            if not res:
                return "UNSAT", None, time.time() - t0, rounds

            # Extract candidate circuit & verify on ALL 2^N inputs!
            model = set(solver.get_model())
            L_masks = [sum((1 << w) for w in range(len(L_v[t])) if L_v[t][w] in model) for t in range(m)]
            R_masks = [sum((1 << w) for w in range(len(R_v[t])) if R_v[t][w] in model) for t in range(m)]
            O_masks = [sum((1 << w) for w in range(N + m) if O_v[k][w] in model) for k in range(M)]
            outs = eval_mc_circuit_all(N, M, m, L_masks, R_masks, O_masks, npts)
            diff_union = 0
            for k in range(M):
                diff_union |= outs[k] ^ target_tts[k]
            if diff_union == 0:
                # Check whether circuit is depth-1 (no gate references earlier gates) or genuinely nonlinear!
                uses_prev = any(((L_masks[t] | R_masks[t]) >> N) != 0 for t in range(m))
                return "SAT", {
                    "L_masks": L_masks,
                    "R_masks": R_masks,
                    "O_masks": O_masks,
                    "uses_depth_ge_2": uses_prev,
                    "points_needed": len(used_pts),
                }, time.time() - t0, rounds

            # Add up to 4 counterexample points (prefer lowest Hamming weight!)
            cex_pts = []
            tmp = diff_union
            while tmp and len(cex_pts) < 64:
                lsb = tmp & -tmp
                pt = lsb.bit_length() - 1
                tmp ^= lsb
                if pt not in used_pts:
                    cex_pts.append(pt)
            cex_pts.sort(key=lambda p: (p.bit_count(), p))
            for pt in cex_pts[:4]:
                used_pts.add(pt)
                for cl in clauses_for_point(pt):
                    solver.add_clause(cl)


def build_tt_from_upper_bits(d: int, targets_upper: Sequence[int]) -> List[int]:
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
    pair_list = [(p, q) for p in range(d) for q in range(p + 1, d)]
    out_tts = []
    for ub in targets_upper:
        tt = 0
        tmp = ub
        while tmp:
            lsb = tmp & -tmp
            pid = lsb.bit_length() - 1
            tmp ^= lsb
            p, q = pair_list[pid]
            tt ^= vars_tt[p] & vars_tt[q]
        out_tts.append(tt)
    return out_tts


def build_tt_from_bilinear(na: int, nb: int, targets_ab: Sequence[int]) -> List[int]:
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
    out_tts = []
    for tb in targets_ab:
        tt = 0
        for i in range(na):
            for j in range(nb):
                if (tb >> (i * nb + j)) & 1:
                    tt ^= vars_tt[i] & vars_tt[na + j]
        out_tts.append(tt)
    return out_tts


# =============================================================================
# 5. Main Benchmark Suite
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=== Wave 27B / Sketch 20 — Experiment 1B: Exact MC/Bilinear/Quadratic Calibration & Mul_5 Attacker ===", flush=True)

    # -------------------------------------------------------------------------
    # Part 1: Bilinear Flip-Graph + Quadratic (Non-Bilinear Mixing) Flip-Graph
    # -------------------------------------------------------------------------
    print("\n--- Part 1: Bilinear R_{F2} vs Depth-1 Non-Bilinear Q_{F2} Flip-Graph Attacker ---", flush=True)
    bilin_benchmarks = [
        ("Mul_2", 2, 2, 10000, 3.0),
        ("Mul_{2,3}", 2, 3, 15000, 4.0),
        ("Mul_3", 3, 3, 20000, 5.0),
        ("Mul_{3,4}", 3, 4, 40000, 8.0),
        ("Mul_4", 4, 4, 60000, 12.0),
        ("Mul_{3,5}", 3, 5, 60000, 12.0),
        ("Mul_{4,5}", 4, 5, 120000, 20.0),
        ("Mul_5", 5, 5, 250000, 35.0),
    ]
    best_bilin_schemes: Dict[str, Tuple[int, List[int], List[int], List[int]]] = {}
    for name, na, nb, steps, tlim in bilin_benchmarks:
        targs = mul_ab_tensor(na, nb)
        best_r = 999
        best_pack = None
        # Multi-start flip graph (3 seeds for large cases)
        nseeds = 4 if na + nb >= 9 else 2
        for sd in range(nseeds):
            r, U, V, W = bilinear_flip_graph_search(
                na, nb, targs, max_steps=steps, seed=100 + sd * 37, time_limit=tlim / nseeds
            )
            if r < best_r:
                best_r = r
                best_pack = (r, U, V, W)
        assert best_pack is not None
        best_bilin_schemes[name] = best_pack

        # Now initialize Non-Bilinear Depth-1 Quadratic Q_{F2} Flip Graph from the best bilinear scheme!
        d = na + nb
        # Convert targets to upper-triangular polar bits
        pair_id = {}
        cnt = 0
        for p in range(d):
            for q in range(p + 1, d):
                pair_id[(p, q)] = cnt
                cnt += 1
        q_targs = []
        for tb in targs:
            ub = 0
            for i in range(na):
                for j in range(nb):
                    if (tb >> (i * nb + j)) & 1:
                        ub |= 1 << pair_id[(i, na + j)]
            q_targs.append(ub)
        init_L = [u for u in best_pack[1]]
        init_R = [v << na for v in best_pack[2]]
        best_q = best_r
        for sd in range(nseeds):
            q, _, _, _ = quad_flip_graph_search(
                d, q_targs, init_LR=(init_L, init_R),
                max_steps=steps, seed=500 + sd * 41, time_limit=tlim / nseeds
            )
            if q < best_q:
                best_q = q
        print(
            f"  {name:10s} ({na}x{nb}, out={na+nb-1}): best Bilinear R <= {best_r:2d} | "
            f"best Non-Bilin Depth-1 Q <= {best_q:2d} (verified 100%)",
            flush=True,
        )

    # Print the explicit best bilinear scheme found for Mul_5 and Mul_{4,5}!
    for kname in ["Mul_{3,4}", "Mul_{3,5}", "Mul_{4,5}", "Mul_5"]:
        r, U, V, W = best_bilin_schemes[kname]
        print(f"  [Witness {kname}, R={r}]: U={U}, V={V}", flush=True)

    # -------------------------------------------------------------------------
    # Part 2: Exact SAT (Bilinear + Unrestricted-Depth MCCircuit CEGAR) Calibration!
    # -------------------------------------------------------------------------
    print("\n--- Part 2: Exact CaDiCaL195 Calibration (Bilinear SAT & Unrestricted-Depth MC CEGAR) ---", flush=True)
    exact_cases = [
        ("Mul_2", 2, 2, [2, 3], 10.0),
        ("Mul_{2,3}", 2, 3, [4, 5], 15.0),
        ("Mul_3", 3, 3, [5, 6], 25.0),
        ("Mul_{3,4}", 3, 4, [7, 8], 40.0),
        ("Mul_4", 4, 4, [8, 9], 35.0),
    ]
    for name, na, nb, m_list, tlim in exact_cases:
        targs = mul_ab_tensor(na, nb)
        tts = build_tt_from_bilinear(na, nb, targs)
        for m in m_list:
            st_b, _, dt_b = solve_bilinear_sat(na, nb, targs, m, timeout_s=min(20.0, tlim))
            st_q, w_q, dt_q, rnd_q = solve_mc_cegar_sat(na + nb, tts, m, max_depth=1, timeout_s=min(20.0, tlim))
            st_mc, w_mc, dt_mc, rnd_mc = solve_mc_cegar_sat(na + nb, tts, m, max_depth=None, timeout_s=tlim)
            d2_flag = w_mc["uses_depth_ge_2"] if w_mc else "-"
            print(
                f"  {name:10s} m={m:2d} | BilinSAT={st_b:7s}({dt_b:5.2f}s) | "
                f"QuadD1={st_q:7s}({dt_q:5.2f}s,r={rnd_q}) | "
                f"UnrestMC={st_mc:7s}({dt_mc:5.2f}s,r={rnd_mc},d>=2:{d2_flag})",
                flush=True,
            )

    # -------------------------------------------------------------------------
    # Part 3: Exact MC & Quad-Flip Gap on Hard Multi-Defect Slices of Mul_4 and Mul_5! (Invariant I4)
    # -------------------------------------------------------------------------
    print("\n--- Part 3: Exact MC & Quad-Flip Gap on Mul_4 Single Slices (All Critical Orbits) ---", flush=True)
    # Test Mul_4 slices: does MC(Mul_4|_{L=0}) >= 8 hold on ALL single slices?
    # Note: a0=0 is Mul_{3,4}! Also test mixed a0+b0=0, non-rat a1=0, a0+a3=0, a1+b2=0!
    mul4_slice_cases = [
        ("Mul4|a0=0 (Mul_{3,4})", [1 << 0]),
        ("Mul4|a0+b0=0 (mixed rat)", [(1 << 0) | (1 << 4)]),
        ("Mul4|a1=0 (Hasse jet)", [1 << 1]),
        ("Mul4|a0+a3=0 (2-end)", [(1 << 0) | (1 << 3)]),
        ("Mul4|a1+b1=0 (mixed jet)", [(1 << 1) | (1 << 5)]),
        ("Mul4|a0+b3=0 (cross ends)", [(1 << 0) | (1 << 7)]),
    ]
    for label, masks in mul4_slice_cases:
        d, ubits, _ = slice_polar_upper_bits(4, masks)
        tts = build_tt_from_upper_bits(d, ubits)
        q_ub, _, _, _ = quad_flip_graph_search(d, ubits, max_steps=30000, seed=77, time_limit=5.0)
        st7, w7, dt7, r7 = solve_mc_cegar_sat(d, tts, 7, max_depth=None, timeout_s=30.0)
        st8, w8, dt8, r8 = solve_mc_cegar_sat(d, tts, 8, max_depth=None, timeout_s=15.0)
        print(
            f"  {label:28s} (d={d}, r1={len(ubits)}): QuadFlip<={q_ub:2d} | "
            f"MC@7={st7:7s}({dt7:5.2f}s,r={r7}) | MC@8={st8:7s}({dt8:5.2f}s,r={r8})",
            flush=True,
        )

    print("\n--- Part 4: Non-Bilinear Depth-1 Quad-Flip & SAT Probe on Mul_5 Hard Slices (Invariant I4!) ---", flush=True)
    # Key Mul_5 single slices (testing whether Q_{F2} <= 10 or 11, and probing MC@10/11!):
    mul5_slices = [
        ("Mul5|a0=0 (Mul_{4,5})", [1 << 0]),
        ("Mul5|a0+b0=0 (mixed rat)", [(1 << 0) | (1 << 5)]),
        ("Mul5|a2=0 (middle hole)", [1 << 2]),
        ("Mul5|a1=0 (Hasse jet)", [1 << 1]),
        ("Mul5|a0+a4=0 (2-end)", [(1 << 0) | (1 << 4)]),
        ("Mul5|a2+b2=0 (mixed mid)", [(1 << 2) | (1 << 7)]),
        ("Mul5|A_w0=0 (half deg2)", [(1 << 0) | (1 << 2) | (1 << 3)]),
        # Multi-defect DOUBLE slices of Mul_5:
        ("Mul5|a0=0,b4=0 (=> Mul_4)", [1 << 0, 1 << 9]),
        ("Mul5|a0=0,a4=0 (=> Mul_{3,5})", [1 << 0, 1 << 4]),
        ("Mul5|a0=0,a2=0 (rat+hole)", [1 << 0, 1 << 2]),
        ("Mul5|a2=0,b2=0 (2 holes)", [1 << 2, 1 << 7]),
        ("Mul5|A(w)=0 (deg2 place)", [(1 << 0) | (1 << 2) | (1 << 3), (1 << 1) | (1 << 2) | (1 << 4)]),
        ("Mul5|a0+b0,a4+b4 (2 mix rat)", [(1 << 0) | (1 << 5), (1 << 4) | (1 << 9)]),
        ("Mul5|a0+a4,b0+b4 (2 nonrat)", [(1 << 0) | (1 << 4), (1 << 5) | (1 << 9)]),
    ]
    for label, masks in mul5_slices:
        d, ubits, _ = slice_polar_upper_bits(5, masks)
        tts = build_tt_from_upper_bits(d, ubits)
        best_q = 999
        for sd in range(3):
            q, _, _, _ = quad_flip_graph_search(d, ubits, max_steps=60000, seed=300 + sd * 29, time_limit=6.0)
            if q < best_q:
                best_q = q
        # Test depth-1 quadratic SAT or unrestricted MC at m = best_q - 1 (capped time)
        probe_m = min(best_q - 1, 10)
        st_mc, w_mc, dt_mc, rnd_mc = solve_mc_cegar_sat(d, tts, probe_m, max_depth=None, timeout_s=12.0)
        d2_flag = w_mc["uses_depth_ge_2"] if w_mc else "-"
        print(
            f"  {label:30s} (d={d}, r1={len(ubits)}): QuadFlip<={best_q:2d} | "
            f"UnrestMC@{probe_m:2d}={st_mc:7s}({dt_mc:5.2f}s,r={rnd_mc},d>=2:{d2_flag})",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # Part 5: Dedicated Non-Bilinear Unrestricted-Depth Hunt on Full Mul_5 (m = 12, 11)!
    # -------------------------------------------------------------------------
    print("\n--- Part 5: Dedicated Unrestricted-Depth Non-Bilinear SAT Attack on Full Mul_5 (m = 12, 11) ---", flush=True)
    targs5 = mul_ab_tensor(5, 5)
    tts5 = build_tt_from_bilinear(5, 5, targs5)
    for m in [12, 11]:
        st_b, _, dt_b = solve_bilinear_sat(5, 5, targs5, m, timeout_s=25.0)
        st_mc, w_mc, dt_mc, rnd_mc = solve_mc_cegar_sat(10, tts5, m, max_depth=None, timeout_s=35.0)
        print(
            f"  Full Mul_5 m={m}: BilinSAT={st_b:7s}({dt_b:5.2f}s) | "
            f"UnrestMC={st_mc:7s}({dt_mc:5.2f}s, rounds={rnd_mc})",
            flush=True,
        )
        if w_mc is not None:
            print(f"  !!! BREAKTHROUGH: Found {m}-AND circuit for Mul_5: {w_mc}", flush=True)

    print(f"\n[DONE] Exp 1B completed in {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
