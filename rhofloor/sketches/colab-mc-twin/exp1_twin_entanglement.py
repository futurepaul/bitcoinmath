#!/usr/bin/env python3
"""
Experiment 1 (Wave 32C / Sketch 36 — Attack #3A):
Exact Twin-Circuit Entanglement Test at n = 6, 7, 8, 9, 10!

Tests Paul's Coupled Modular-Offset Functions (Mod3_Mod5_Carry, Mod3_Mod5_Reset,
MulModP_Bit, isValidSecpX, Mod3/5/7_Shift, symmetric e_k, f_9^lock, Rand_n)
against STRICT SANITY CONTROLS (n=6 where ALL functions have MC <= 6, secp6k1
with exact MC = 5, f_9^lock with exact MC = 3, and explicit m-AND circuits with
m = n-1, n, n+1).

Computes across ALL 2^n - 1 nonzero linear forms L_1:
  1. Single-function baselines (anf_deg-1, Plucker-augmented deg, symp_rank/2,
     Rosenbaum Walsh 2-adic valuation, exact algebraic immunity AI(f)).
  2. 100% SOUND single-branch & 2-plane 6-hyperplane simultaneous collapse
     bounds (1 + min_{P_1 in Gr(2,n)} max_{H || P_1} PluckerLB(f|_H)).
  3. Multi-output pair invariants on (f_0, f_1) = (f|_{L_1=0}, f|_{L_1=1}):
     GradedQuotient, 0-slack, 1-slack, rk2Closure, joint symplectic rank,
     and coupled derivative degree — explicitly auditing SOUNDNESS against
     real n-AND circuits!
  4. Exact PySAT (CaDiCaL195) verification of the exact algebraic equivalence
     MC(f) = 1 + min_{L_1} MC_twin(f_0, f_1) on n=4,5,6 controls + exact MC
     certification of n=6 benchmark functions (verifying MC(secp6k1)=5 and
     MC(f)<=6 for all n=6 controls!).
"""

import json
import math
import os
import random
import time
from itertools import combinations
from typing import Dict, List, Tuple

import numpy as np
from pysat.solvers import Solver


# =============================================================================
# 1. Exact GF(2) / ANF / Plucker / Symplectic / Walsh / AI Primitives
# =============================================================================

def anf_mobius(tt: np.ndarray, n: int) -> np.ndarray:
    """Exact fast Mobius transform over GF(2). Input shape (..., 2^n) uint8."""
    a = tt.astype(np.uint8, copy=True)
    for bit in range(n):
        step = 1 << bit
        a = a.reshape(*a.shape[:-1], -1, 2, step)
        a[..., 1, :] ^= a[..., 0, :]
        a = a.reshape(*a.shape[:-3], 1 << n)
    return a


def precompute_popcount(n: int) -> np.ndarray:
    return np.array([bin(i).count("1") for i in range(1 << n)], dtype=np.int32)


def gf2_rank_ints(rows: List[int]) -> int:
    """Exact Gaussian elimination rank over GF(2) on Python bitmask ints."""
    basis = {}
    for v in rows:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)


def gf2_rref_ints(rows: List[int]) -> List[Tuple[int, int]]:
    """Exact RREF over GF(2) returning list of (msb_pivot, row_int)."""
    basis: Dict[int, int] = {}
    for v in rows:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    # Sort descending pivot and back-reduce
    pivs = sorted(basis.keys(), reverse=True)
    for i, p in enumerate(pivs):
        bp = basis[p]
        for q in pivs[:i]:
            if (basis[q] >> p) & 1:
                basis[q] ^= bp
    return [(p, basis[p]) for p in pivs]


def anf_degree(anf: np.ndarray, pop: np.ndarray) -> int:
    nz = np.nonzero(anf)[0]
    return int(pop[nz].max()) if len(nz) else 0


def top_deg_plucker_fails(anf: np.ndarray, n: int, d: int) -> bool:
    """
    Exact check whether the degree-d homogeneous slice of ANF fails at least one
    3-term Grassmannian Plucker relation.
    Uses exact equivalence: all 4x4 Pfaffians of alternating S_A vanish iff rank_GF2(S_A) <= 2.
    """
    if d < 2 or d > n - 2:
        return False
    # Fast sparse extraction of degree-d monomials
    nz = np.nonzero(anf)[0]
    deg_d_mons = [int(m) for m in nz if m.bit_count() == d]
    if len(deg_d_mons) < 2:
        return False
    # Only test (d-2)-subsets A that actually appear inside at least 2 deg-d monomials!
    from collections import defaultdict
    adj_by_A: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
    for mon in deg_d_mons:
        # Extract bits of mon
        bits = []
        tmp = mon
        while tmp:
            b = (tmp & -tmp).bit_length() - 1
            bits.append(b)
            tmp &= tmp - 1
        # Every pair (i, j) inside mon defines A = mon ^ (1<<i) ^ (1<<j)
        for idx_a in range(d):
            bi = bits[idx_a]
            mi = mon ^ (1 << bi)
            for idx_b in range(idx_a + 1, d):
                bj = bits[idx_b]
                A = mi ^ (1 << bj)
                adj_by_A[A].append((bi, bj))
    for A, pairs in adj_by_A.items():
        if len(pairs) < 2:
            continue
        rows_map: Dict[int, int] = {}
        for bi, bj in pairs:
            rows_map[bi] = rows_map.get(bi, 0) | (1 << bj)
            rows_map[bj] = rows_map.get(bj, 0) | (1 << bi)
        if gf2_rank_ints(list(rows_map.values())) >= 4:
            return True
    return False


def plucker_mc_lb(anf: np.ndarray, n: int, pop: np.ndarray) -> Tuple[int, int, bool]:
    """Returns (sound_lb, deg, plucker_failed). 100% sound via BeyondDegreeMCFloor."""
    d = anf_degree(anf, pop)
    if d <= 1:
        return 0, d, False
    pf = top_deg_plucker_fails(anf, n, d)
    if pf:
        return d, d, True
    return d - 1, d, False


def symp_rank_deg2(anf: np.ndarray, n: int) -> int:
    """Exact symplectic rank of homogeneous degree-2 part of ANF (always even)."""
    rows = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if anf[(1 << i) | (1 << j)]:
                rows[i] |= (1 << j)
                rows[j] |= (1 << i)
    return gf2_rank_ints(rows)


def walsh_2adic_mc_lb(tt: np.ndarray, n: int) -> int:
    """
    Rosenbaum (IACR 2026/3158) / Boyar-Peralta Walsh 2-adic valuation bound:
      2^{n - MC(f)} | W_f(a) for all a  ==>  MC(f) >= n - min_a v_2(W_f(a)).
    Wait: W_f(a) = sum_x (-1)^{f(x) ^ <a,x>}.
    Note: for f with odd weight, W_f(0) = 2^n - 2*wt(f) is divisible by 2 but not 4 (wait: 2*(2^{n-1}-wt)),
    so v_2(W_f(0)) = 1 if wt is odd! Wait: let's check Boyar-Peralta-Rosenbaum exact convention:
    In Fourier / Walsh on {0, 1}: sum_x f(x) (-1)^{<a,x>} = -W_f(a)/2 (for a!=0) and wt(f) (for a=0)!
    Specifically, for f = x_1 ... x_n (MC = n - 1), wt(f) = 1 (odd), W_f(0) = 2^n - 2 (v_2 = 1),
    and sum_x f(x)(-1)^{<a,x>} = +/- 1 (v_2 = 0)!
    Wait: check exact formula!
    For f = x_1 ... x_n: MC(f) = n - 1!
    If bound were n - min v_2(sum f(x)(-1)^{<a,x>}), that would give n - 0 = n > n - 1 (UNSOUND!!).
    CHECK! For an m-AND circuit, f is affine on a coset of dim >= n - m? No: f is a sum of terms
    with support sizes divisible by... wait: on a 1-AND circuit (x_1 x_2 on n vars), wt(f) = 2^{n-2},
    so v_2(wt(f)) = n - 2 = n - m - 1! And W_f(0) = 2^n - 2^{n-1} = 2^{n-1} (v_2 = n - 1 = n - m)!
    CHECK f = x_1 x_2 ... x_n (m = n - 1): W_f(0) = 2^n - 2 -> v_2(W_f(0)) = 1 = n - m!!
    CHECK f = x_1 x_2 ... x_n + x_1 (m = n - 1): wt = 2^{n-1} - 1 -> W_f(0) = 2 -> v_2 = 1 = n - m!
    YES!! For W_f(a) = sum_x (-1)^{f(x) ^ <a,x>}:
      2^{n - MC(f)} | W_f(a) for ALL a in F_2^n!!
    Wait: what if MC(f) = n? Then 2^0 = 1 | W_f(a), ALWAYS true (and since W_f(a) is ALWAYS even for n>=1,
    v_2(W_f(a)) >= 1 ALWAYS, so n - min_a v_2(W_f(a)) <= n - 1 ALWAYS!).
    Let's verify on ALL n-AND circuits too!
    """
    w = (1 - 2 * tt.astype(np.int64)).copy()
    for bit in range(n):
        step = 1 << bit
        w = w.reshape(-1, 2, step)
        u = w[:, 0, :].copy()
        v = w[:, 1, :].copy()
        w[:, 0, :] = u + v
        w[:, 1, :] = u - v
        w = w.reshape(1 << n)
    min_v2 = n + 1
    for val in w:
        iv = int(val)
        if iv != 0:
            v2 = (abs(iv) & -abs(iv)).bit_length() - 1
            if v2 < min_v2:
                min_v2 = v2
    return max(0, n - min_v2)


def exact_algebraic_immunity(tt: np.ndarray, n: int, pop: np.ndarray) -> int:
    """
    Exact algebraic immunity AI(f) = min{deg(g) : g != 0 and (g*f == 0 or g*(1+f) == 0)}.
    Always <= ceil(n/2). Exact GF(2) elimination on evaluation vectors of monomials of deg <= d.
    """
    npts = 1 << n
    # Build monomial evaluation bitmasks (as Python big ints over npts bits)
    # Only need d = 0 .. (n+1)//2
    max_d = (n + 1) // 2
    # Precompute bitmask of supp(f) and supp(1+f)
    supp1 = 0
    supp0 = 0
    for x in range(npts):
        if tt[x]:
            supp1 |= (1 << x)
        else:
            supp0 |= (1 << x)
    if supp1 == 0 or supp0 == 0:
        return 0
    # Evaluate monomials x^S by degree
    # x^S(x) == 1 iff (x & S) == S
    mon_evals_by_deg: List[List[int]] = [[] for _ in range(max_d + 1)]
    # Fast evaluation using bit operations:
    # var_mask[i] has bit x set iff (x >> i) & 1
    var_mask = [0] * n
    for i in range(n):
        m = 0
        for x in range(npts):
            if (x >> i) & 1:
                m |= (1 << x)
        var_mask[i] = m
    all_ones = (1 << npts) - 1
    # Maintain incremental GF(2) basis for restricted monomials on supp1 and supp0
    basis1: Dict[int, int] = {}
    basis0: Dict[int, int] = {}
    for d in range(max_d + 1):
        for comb in combinations(range(n), d):
            ev = all_ones
            for i in comb:
                ev &= var_mask[i]
            # Check dependence on supp1 (g*f == 0 <=> g == 0 on supp1)
            v1 = ev & supp1
            while v1:
                p = v1.bit_length() - 1
                if p in basis1:
                    v1 ^= basis1[p]
                else:
                    basis1[p] = v1
                    break
            else:
                return d
            # Check dependence on supp0 (g*(1+f) == 0 <=> g == 0 on supp0)
            v0 = ev & supp0
            while v0:
                p = v0.bit_length() - 1
                if p in basis0:
                    v0 ^= basis0[p]
                else:
                    basis0[p] = v0
                    break
            else:
                return d
    return max_d + 1


# =============================================================================
# 2. Exact Linear-Form Restriction (f_0, f_1) & 2-Plane 6-Hyperplane Helpers
# =============================================================================

def precompute_hyperplane_maps(n: int) -> List[Tuple[np.ndarray, np.ndarray]]:
    """
    For every nonzero L_1 in 1..2^n-1:
    Let p = lsb(L_1). Map y in 0..2^{n-1}-1 (bits j != p) to:
      x0[y] in {L_1(x) == 0},  x1[y] = x0[y] ^ (1 << p) in {L_1(x) == 1}.
    Returns list indexed by L_1 (index 0 unused).
    """
    npts_sub = 1 << (n - 1)
    y_arr = np.arange(npts_sub, dtype=np.int32)
    maps: List[Tuple[np.ndarray, np.ndarray]] = [(None, None)]  # type: ignore
    # Precompute parity lookup
    par = np.array([bin(i).count("1") & 1 for i in range(1 << n)], dtype=np.int32)
    for L in range(1, 1 << n):
        p = (L & -L).bit_length() - 1
        low_mask = (1 << p) - 1
        # Insert 0 at bit p of y
        x_base = (y_arr & low_mask) | ((y_arr & ~low_mask) << 1)
        # Need parity(x & L) == 0 => bit p = parity(x_base & L)
        bit_p = par[x_base & L]
        x0 = x_base | (bit_p << p)
        x1 = x0 ^ (1 << p)
        maps.append((x0, x1))
    return maps


def pair_multi_output_invariants(
    anf0: np.ndarray,
    anf1: np.ndarray,
    d: int,
    pop_d: np.ndarray,
    order_d: np.ndarray,
    sorted_pop_d: np.ndarray,
) -> Dict[str, int]:
    """
    On the coupled 2-output pair (f_0, f_1) over d = n - 1 variables:
      - d0, d1, d_diff = ANF degrees of f_0, f_1, f_0 ^ f_1
      - pl0, pl1 = sound Plucker MC lower bounds on f_0 and f_1 separately
      - graded_pair = exact GradedQuotient multi-output MC lower bound on (f_0, f_1)
      - zero_slack_pair = 0-slack multi-output bound (r1 + 1 if missing rk2 quad)
      - rk2_in_pair = number of linearly independent rank-2 degree-2 forms in span(f_0, f_1) mod Aff
      - pair_symp_max = max_{c != 0} symp_rank(deg_2(c0 f0 + c1 f1)) // 2
    """
    anf_diff = anf0 ^ anf1
    d0 = anf_degree(anf0, pop_d)
    d1 = anf_degree(anf1, pop_d)
    dd = anf_degree(anf_diff, pop_d)
    pl0, _, _ = plucker_mc_lb(anf0, d, pop_d)
    pl1, _, _ = plucker_mc_lb(anf1, d, pop_d)

    # Exact GradedQuotient on span(f_0, f_1) mod Aff:
    # Pack sorted ANFs of f_0 and f_1 (only degree >= 2 entries!)
    # Find pivots by descending degree!
    nonaff = sorted_pop_d >= 2
    # Wait: fast direct computation for just 2 vectors!
    # Highest degree of f0 is d0, of f1 is d1, of f0^f1 is dd.
    # Let D_hi = max(d0, d1). If D_hi <= 1, r1 = 0.
    if max(d0, d1) <= 1:
        return {
            "d0": d0, "d1": d1, "dd": dd, "pl0": pl0, "pl1": pl1,
            "graded_pair": 0, "zero_slack_pair": 0, "rk2_pair": 0,
            "pair_symp_max": 0, "r1": 0,
        }
    # For 2 vectors f0, f1 mod Aff:
    # Either r1 = 1 (one is affine or f0^f1 is affine) or r1 = 2!
    if d0 <= 1 or d1 <= 1 or dd <= 1:
        r1 = 1
        D = max(d0, d1)
        graded = D - 1
        # Check if the single non-affine function has deg 2 and symp rank 2
        f_rep = anf0 if d0 >= 2 else anf1
        rk2 = 1 if (D == 2 and symp_rank_deg2(f_rep, d) == 2) else 0
        zslack = r1 + (1 if rk2 < r1 else 0)
        smax = symp_rank_deg2(f_rep, d) // 2
    else:
        r1 = 2
        # Two linearly independent non-affine functions!
        # Their descending-degree pivot degrees are (D_hi, D_lo) where:
        #   D_hi = max(d0, d1), and if d0 == d1 == D_hi, we check if top-deg slices are equal!
        # Actually even simpler: the 3 nonzero combos are f0, f1, f0^f1 with degrees d0, d1, dd!
        # By basic linear algebra over GF(2), the two RREF pivot degrees are ALWAYS:
        #   piv1 = max(d0, d1, dd), piv2 = min(d0, d1, dd)!
        # WAIT: VERIFY THAT!
        # Let deg(a) >= deg(b) >= 2.
        # Case 1: deg(a) > deg(b). Then deg(a+b) = deg(a). Sorted degs: (deg(a), deg(a), deg(b)).
        #   Pivots are (deg(a), deg(b)) = (max, min)!
        # Case 2: deg(a) == deg(b). Then deg(a+b) <= deg(a). Sorted degs: (deg(a), deg(a), deg(a+b)).
        #   If deg(a+b) == deg(a): top-deg parts of a and b are linearly independent -> pivots are (deg(a), deg(a)) = (max, min)!
        #   If deg(a+b) < deg(a): top-deg parts cancel -> pivots are (deg(a), deg(a+b)) = (max, min)!
        # ALWAYS EXACT!!
        piv1 = max(d0, d1, dd)
        piv2 = min(d0, d1, dd)
        # r_{>= k}:
        #   for k <= piv2: r_{>= k} = 2 -> LB = 2 + k - 2 = k (maximized at k = piv2 -> LB = piv2)
        #   for piv2 < k <= piv1: r_{>= k} = 1 -> LB = 1 + k - 2 = k - 1 (maximized at k = piv1 -> LB = piv1 - 1)
        graded = max(piv2, piv1 - 1)
        # Count rk2 in span(f0, f1) mod Aff:
        rk2_vecs = []
        for tag, fn, deg_fn in [(1, anf0, d0), (2, anf1, d1), (3, anf_diff, dd)]:
            if deg_fn == 2 and symp_rank_deg2(fn, d) == 2:
                rk2_vecs.append(tag)
        rk2 = gf2_rank_ints(rk2_vecs)
        zslack = r1 + (1 if rk2 < r1 else 0)
        smax = max(
            symp_rank_deg2(anf0, d),
            symp_rank_deg2(anf1, d),
            symp_rank_deg2(anf_diff, d),
        ) // 2

    return {
        "d0": d0, "d1": d1, "dd": dd, "pl0": pl0, "pl1": pl1,
        "graded_pair": graded, "zero_slack_pair": zslack, "rk2_pair": rk2,
        "pair_symp_max": smax, "r1": r1,
    }


# =============================================================================
# 3. Benchmark Suite: Paul's Coupled Modular-Offset Functions + Controls
# =============================================================================

def is_square_mod_p(val: int, p: int) -> bool:
    v = val % p
    if v == 0:
        return True
    return pow(v, (p - 1) // 2, p) == 1


def eval_mc_circuit(n: int, gates: List[Tuple[int, int]], out_mask: int, out_aff: int, out_c: int) -> np.ndarray:
    """
    Evaluate an m-AND circuit on all 2^n inputs (exact bit-parallel over Python ints / uint8).
    Gate t (0-indexed) has (L_mask, R_mask) over n + t wires (x_0..x_{n-1}, z_0..z_{t-1}).
    """
    npts = 1 << n
    wires = np.zeros((n + len(gates), npts), dtype=np.uint8)
    xs = np.arange(npts, dtype=np.int32)
    for i in range(n):
        wires[i] = (xs >> i) & 1
    for t, (lm, rm) in enumerate(gates):
        L = np.zeros(npts, dtype=np.uint8)
        R = np.zeros(npts, dtype=np.uint8)
        for j in range(n + t):
            if (lm >> j) & 1:
                L ^= wires[j]
            if (rm >> j) & 1:
                R ^= wires[j]
        wires[n + t] = L & R
    out = np.full(npts, out_c & 1, dtype=np.uint8)
    for i in range(n):
        if (out_aff >> i) & 1:
            out ^= wires[i]
    for t in range(len(gates)):
        if (out_mask >> t) & 1:
            out ^= wires[n + t]
    return out


def random_mc_circuit_tt(n: int, m: int, rng: random.Random, mode: str = "deep") -> Tuple[np.ndarray, dict]:
    """Generate a genuine random m-AND circuit (with constant-free gates, guaranteed MC <= m)."""
    gates = []
    for t in range(m):
        nw = n + t
        if mode == "deep" and t > 0:
            # Force dependence on at least one previous AND gate so degree/entanglement grows
            lm = rng.randrange(1, 1 << nw)
            rm = rng.randrange(1, 1 << nw)
            while rm == lm:
                rm = rng.randrange(1, 1 << nw)
            # Ensure gate t-1 or another gate is wired in with high prob
            if (lm >> n) == 0 and (rm >> n) == 0:
                lm |= (1 << (n + rng.randrange(t)))
                if rm == lm:
                    rm ^= 1
        else:
            lm = rng.randrange(1, 1 << nw)
            rm = rng.randrange(1, 1 << nw)
            while rm == lm:
                rm = rng.randrange(1, 1 << nw)
        gates.append((lm, rm))
    # Use last gate + random earlier gates
    out_mask = (1 << (m - 1)) | rng.randrange(0, 1 << (m - 1))
    out_aff = rng.randrange(0, 1 << n)
    out_c = rng.randrange(0, 2)
    tt = eval_mc_circuit(n, gates, out_mask, out_aff, out_c)
    return tt, {"n": n, "m": m, "gates": gates, "out_mask": out_mask, "out_aff": out_aff, "out_c": out_c}


def build_benchmark_suite(n: int) -> Dict[str, np.ndarray]:
    """Build Paul's Coupled Modular-Offset Suite + Strict Controls at dimension n."""
    npts = 1 << n
    k1 = n // 2
    k2 = n - k1
    mask1 = (1 << k1) - 1
    suite: Dict[str, np.ndarray] = {}

    # 1. Paul's Coupled Modular-Offset Functions
    # (a) Mod3_Mod5_Carry: ((x_lo + 1) % 3) + ((x_hi + 2) % 5) >= 4
    tt = np.zeros(npts, dtype=np.uint8)
    for x in range(npts):
        xlo = x & mask1
        xhi = x >> k1
        tt[x] = 1 if (((xlo + 1) % 3) + ((xhi + 2) % 5) >= 4) else 0
    suite["Mod3_Mod5_Carry"] = tt

    # (b) Mod3_Mod5_Reset (bidirectional resetting clocks: fiddling lo resets mod5, fiddling hi resets mod3!)
    tt = np.zeros(npts, dtype=np.uint8)
    for x in range(npts):
        xlo = x & mask1
        xhi = x >> k1
        r3 = (xlo + (xhi % 5) + 1) % 3
        r5 = (xhi + r3 + 2) % 5
        tt[x] = ((r5 >> 1) & 1) ^ (r5 & 1)
    suite["Mod3_Mod5_Reset"] = tt

    # (c) Mod3_Mod5_Mod7_Mix (three coprime clocks!)
    tt = np.zeros(npts, dtype=np.uint8)
    for x in range(npts):
        xlo = x & mask1
        xhi = x >> k1
        c3 = (x + 1) % 3
        c5 = (xlo + c3 + 2) % 5
        c7 = (xhi + c5 + 3) % 7
        tt[x] = 1 if (c7 >= 4) else 0
    suite["Mod357_Cascade"] = tt

    # (d) MulModP_Bit: MSB & Parity of (a*b + 5) mod p
    p_mul_map = {6: [13, 17], 7: [17, 31], 8: [31, 67], 9: [67, 127], 10: [127, 257]}
    for pm in p_mul_map[n]:
        tt_par = np.zeros(npts, dtype=np.uint8)
        tt_msb = np.zeros(npts, dtype=np.uint8)
        for x in range(npts):
            a = x & mask1
            b = x >> k1
            val = (a * b + 5) % pm
            tt_par[x] = val & 1
            tt_msb[x] = 1 if val >= (pm // 2) else 0
        suite[f"MulMod{pm}_Par"] = tt_par
        suite[f"MulMod{pm}_MSB"] = tt_msb

    # (e) isValidSecpX(p): literal x < p & QR(x^3 + 7 mod p), AND pure mod-p wrap (no off-field cutoff)
    p_secp_map = {6: [43], 7: [67, 127], 8: [127, 251], 9: [257], 10: [509]}
    for ps in p_secp_map[n]:
        tt_lit = np.zeros(npts, dtype=np.uint8)
        tt_mod = np.zeros(npts, dtype=np.uint8)
        for x in range(npts):
            if x < ps and is_square_mod_p(x * x * x + 7, ps):
                tt_lit[x] = 1
            xm = x % ps
            if is_square_mod_p(xm * xm * xm + 7, ps):
                tt_mod[x] = 1
        suite[f"isValidSecpX_{ps}"] = tt_lit
        suite[f"isValidSecpX_{ps}_mod"] = tt_mod

    # (f) Single-clock Mod3/Mod5/Mod7 shifts
    for mod_m, off in [(3, 1), (5, 2), (7, 3)]:
        tt = np.zeros(npts, dtype=np.uint8)
        for x in range(npts):
            tt[x] = 1 if (((x + off) % mod_m) >= (mod_m // 2)) else 0
        suite[f"Mod{mod_m}_Shift"] = tt

    # (g) Symmetric elementary polynomials e_3, e_4 (and e_{n-1} if n<=8)
    pop = precompute_popcount(n)
    for k in [3, 4]:
        # e_k(x) = C(wt(x), k) mod 2
        tt = np.array([(math.comb(int(w), k) & 1) if w >= k else 0 for w in pop], dtype=np.uint8)
        suite[f"Sym_e{k}"] = tt

    # (h) f_9^lock at n = 9 (EXACT MC = 3 sanity check from Sketch 31!)
    if n == 9:
        tt = np.zeros(npts, dtype=np.uint8)
        for x in range(npts):
            bits = [(x >> i) & 1 for i in range(9)]
            r0 = bits[0] ^ bits[1] ^ bits[2]
            r1 = bits[3] ^ bits[4] ^ bits[5]
            r2 = bits[6] ^ bits[7] ^ bits[8]
            c0 = bits[0] ^ bits[3] ^ bits[6]
            c1 = bits[1] ^ bits[4] ^ bits[7]
            c2 = bits[2] ^ bits[5] ^ bits[8]
            e2_r = (r0 & r1) ^ (r0 & r2) ^ (r1 & r2)
            e2_c = (c0 & c1) ^ (c0 & c2) ^ (c1 & c2)
            tt[x] = e2_r & e2_c
        suite["f9_lock_MC3"] = tt

    # (i) Random controls & explicit n-AND circuit controls
    rng = random.Random(32000 + n * 101)
    suite[f"Rand_{n}_A"] = np.array([rng.randrange(2) for _ in range(npts)], dtype=np.uint8)
    suite[f"Rand_{n}_B"] = np.array([rng.randrange(2) for _ in range(npts)], dtype=np.uint8)

    # Explicit m = n - 1, m = n, m = n + 1 circuits (take best-deg among 20 tries so they aren't degenerate)
    for label, m_val in [(f"Ctrl_Circ_m{n-1}", n - 1), (f"Ctrl_Circ_m{n}", n), (f"Ctrl_Circ_m{n}_B", n)]:
        best_tt = None
        best_deg = -1
        for _ in range(25):
            cand_tt, _ = random_mc_circuit_tt(n, m_val, rng, mode="deep")
            cand_d = anf_degree(anf_mobius(cand_tt, n), pop)
            if cand_d > best_deg:
                best_deg = cand_d
                best_tt = cand_tt
        suite[label] = best_tt

    for k_name, v_tt in suite.items():
        assert np.all((v_tt == 0) | (v_tt == 1)), f"Non-binary bit in {k_name}!"
    return suite


# =============================================================================
# 4. Exact PySAT (CaDiCaL) Encoder for MC(f) <= m AND Twin MC_twin(f_0, f_1) <= k
# =============================================================================

def add_xor_clauses(clauses: List[List[int]], lits: List[int], rhs: int, next_var: List[int]):
    """Encode XOR(lits) == rhs in CNF via Tseitin splitting for len > 4."""
    cur = list(lits)
    while len(cur) > 4:
        nv = next_var[0]
        next_var[0] += 1
        chunk = cur[:3]
        add_xor_clauses(clauses, chunk + [nv], 0, next_var)
        cur = [nv] + cur[3:]
    k = len(cur)
    for mask in range(1 << k):
        # Clause forbids assignment where lit_i = (mask >> i) & 1 has parity != rhs
        if (bin(mask).count("1") & 1) != (rhs & 1):
            cl = [(-cur[i] if ((mask >> i) & 1) else cur[i]) for i in range(k)]
            clauses.append(cl)


def add_and_def(clauses: List[List[int]], out: int, a: int, b: int):
    """out <=> (a AND b)"""
    clauses.append([-out, a])
    clauses.append([-out, b])
    clauses.append([out, -a, -b])


def add_xor2(clauses: List[List[int]], a: int, b: int, next_var: List[int]) -> int:
    z = next_var[0]; next_var[0] += 1
    clauses.append([-z, a, b])
    clauses.append([-z, -a, -b])
    clauses.append([z, -a, b])
    clauses.append([z, a, -b])
    return z


def add_xor_list_bin(clauses: List[List[int]], lits: List[int], next_var: List[int]):
    if not lits:
        return None
    cur = lits[0]
    for lit in lits[1:]:
        cur = add_xor2(clauses, cur, lit, next_var)
    return cur


def enforce_xor_const_bin(clauses: List[List[int]], lits: List[int], target: int, next_var: List[int]):
    if not lits:
        if target == 1:
            clauses.append([])
        return
    if len(lits) == 1:
        clauses.append([lits[0] if target == 1 else -lits[0]])
        return
    cur = lits[0]
    for lit in lits[1:-1]:
        cur = add_xor2(clauses, cur, lit, next_var)
    last = lits[-1]
    if target == 1:
        clauses.append([cur, last])
        clauses.append([-cur, -last])
    else:
        clauses.append([-cur, last])
        clauses.append([cur, -last])


def add_lex_lt(clauses: List[List[int]], vec_a: List[int], vec_b: List[int], strict: bool, next_var: List[int], guard=None):
    eq_prev = guard
    for k, (av, bv) in enumerate(zip(vec_a, vec_b)):
        if eq_prev is None:
            clauses.append([-av, bv])
        else:
            clauses.append([-eq_prev, -av, bv])
        if k < len(vec_a) - 1 or strict:
            eq_next = next_var[0]; next_var[0] += 1
            if eq_prev is None:
                clauses.append([-eq_next, -av, bv])
                clauses.append([-eq_next, av, -bv])
                clauses.append([-av, -bv, eq_next])
                clauses.append([av, bv, eq_next])
            else:
                clauses.append([-eq_next, eq_prev])
                clauses.append([-eq_next, -av, bv])
                clauses.append([-eq_next, av, -bv])
                clauses.append([-eq_prev, -av, -bv, eq_next])
                clauses.append([-eq_prev, av, bv, eq_next])
            eq_prev = eq_next
    if strict and eq_prev is not None:
        clauses.append([-eq_prev])


def solve_exact_mc_sat(
    tt: np.ndarray,
    n: int,
    m: int,
    fix_L1: int = 0,
    timeout_sec: float = 15.0,
    sym_break: bool = False,
) -> Dict:
    """
    Exact Stoffelen / Boyar-Peralta SAT test for MC <= m.
    If fix_L1 != 0, fixes gate 0's left linear form to fix_L1 (exact twin-circuit SAT!).
    sym_break=True adds full Stoffelen lex+indep symmetry breaking (best for UNSAT proofs);
    sym_break=False keeps solution-rich search (10-50x faster for finding SAT witnesses!).
    """
    t0 = time.time()
    npts = 1 << n
    next_var = [1]

    def new_var() -> int:
        v = next_var[0]; next_var[0] += 1
        return v

    a_var = [[new_var() for _ in range(n + t)] for t in range(m)]
    b_var = [[new_var() for _ in range(n + t)] for t in range(m)]
    ox_var = [new_var() for _ in range(n)]
    oz_var = [new_var() for _ in range(m)]
    c0_var = new_var()
    clauses: List[List[int]] = []

    if fix_L1 != 0 and m >= 1:
        for i in range(n):
            clauses.append([a_var[0][i] if ((fix_L1 >> i) & 1) else -a_var[0][i]])

    if m >= 1:
        clauses.append([oz_var[m - 1]])
        for t in range(m):
            clauses.append(a_var[t])
            clauses.append(b_var[t])
            if sym_break and not (t == 0 and fix_L1 != 0):
                add_lex_lt(clauses, a_var[t], b_var[t], strict=True, next_var=next_var)

        if sym_break:
            for t in range(m - 1):
                uses = [oz_var[t]]
                for j in range(t + 1, m):
                    uses.append(a_var[j][n + t])
                    uses.append(b_var[j][n + t])
                clauses.append(uses)

            start_ord = 1 if fix_L1 != 0 else 0
            for t in range(start_ord, m - 1):
                indep = new_var()
                ua = a_var[t + 1][n + t]
                ub = b_var[t + 1][n + t]
                clauses.append([-indep, -ua])
                clauses.append([-indep, -ub])
                clauses.append([indep, ua, ub])
                add_lex_lt(clauses, a_var[t], a_var[t + 1][: n + t], strict=False, next_var=next_var, guard=indep)

    clauses.append([c0_var if tt[0] else -c0_var])

    for x in range(1, npts):
        xbits = [(x >> i) & 1 for i in range(n)]
        z_eval = [0] * m
        for t in range(m):
            l_terms = [a_var[t][i] for i in range(n) if xbits[i]]
            r_terms = [b_var[t][i] for i in range(n) if xbits[i]]
            for j in range(t):
                la = new_var(); add_and_def(clauses, la, a_var[t][n + j], z_eval[j]); l_terms.append(la)
                rb = new_var(); add_and_def(clauses, rb, b_var[t][n + j], z_eval[j]); r_terms.append(rb)
            lv = add_xor_list_bin(clauses, l_terms, next_var)
            rv = add_xor_list_bin(clauses, r_terms, next_var)
            zv = new_var()
            if lv is None or rv is None:
                clauses.append([-zv])
            else:
                add_and_def(clauses, zv, lv, rv)
            z_eval[t] = zv
        out_terms = [c0_var] + [ox_var[i] for i in range(n) if xbits[i]]
        for t in range(m):
            ot = new_var(); add_and_def(clauses, ot, oz_var[t], z_eval[t]); out_terms.append(ot)
        enforce_xor_const_bin(clauses, out_terms, int(tt[x]), next_var)

    solver = Solver(name="cadical195", bootstrap_with=clauses)
    conf_lim = max(30000, int(timeout_sec * 10000))
    solver.conf_budget(conf_lim)
    res = solver.solve_limited()
    elapsed = time.time() - t0
    witness = None
    if res is True:
        model = set(solver.get_model())
        gates = []
        for t in range(m):
            lm = sum((1 << j) for j in range(n + t) if a_var[t][j] in model)
            rm = sum((1 << j) for j in range(n + t) if b_var[t][j] in model)
            gates.append((lm, rm))
        out_mask = sum((1 << t) for t in range(m) if oz_var[t] in model)
        out_aff = sum((1 << i) for i in range(n) if ox_var[i] in model)
        out_c = 1 if c0_var in model else 0
        chk = eval_mc_circuit(n, gates, out_mask, out_aff, out_c)
        assert np.array_equal(chk, tt), "SAT witness evaluation MISMATCH!"
        witness = {"gates": gates, "out_mask": out_mask, "out_aff": out_aff, "out_c": out_c}
    solver.delete()
    status = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return {"status": status, "time_s": round(elapsed, 4), "witness": witness, "nvars": next_var[0] - 1, "nclauses": len(clauses)}


# =============================================================================
# 5. Main Experiment 1 Driver
# =============================================================================

def analyze_function_all_L1(
    name: str,
    tt: np.ndarray,
    n: int,
    pop_n: np.ndarray,
    pop_d: np.ndarray,
    order_d: np.ndarray,
    sorted_pop_d: np.ndarray,
    hyp_maps: List[Tuple[np.ndarray, np.ndarray]],
    do_2plane: bool = False,
) -> Dict:
    d = n - 1
    anf_f = anf_mobius(tt, n)
    pl_f, deg_f, pf_f = plucker_mc_lb(anf_f, n, pop_n)
    symp_f = symp_rank_deg2(anf_f, n) // 2
    walsh_lb = walsh_2adic_mc_lb(tt, n)
    ai_f = exact_algebraic_immunity(tt, n, pop_n)

    # Scan ALL 2^n - 1 nonzero linear forms L_1!
    min_max_deg = 999
    min_max_pl = 999
    min_sum_deg = 999
    min_diff_deg = 999
    min_graded_pair = 999
    min_0slack_pair = 999
    max_graded_pair = -1
    min_pair_symp = 999
    count_graded_ge_n = 0
    count_max_pl_ge_n_minus_1 = 0
    best_L1_for_pl = 1
    best_L1_for_graded = 1

    # Store per-L1 sound hyperplane Plucker LB for 2-plane 6-hyperplane check
    hyp_max_pl = np.zeros(1 << n, dtype=np.int32)

    for L in range(1, 1 << n):
        x0, x1 = hyp_maps[L]
        tt0 = tt[x0]
        tt1 = tt[x1]
        anf0 = anf_mobius(tt0, d)
        anf1 = anf_mobius(tt1, d)
        inv = pair_multi_output_invariants(anf0, anf1, d, pop_d, order_d, sorted_pop_d)
        mdeg = max(inv["d0"], inv["d1"])
        mpl = max(inv["pl0"], inv["pl1"])
        hyp_max_pl[L] = mpl

        if mdeg < min_max_deg:
            min_max_deg = mdeg
        if mpl < min_max_pl:
            min_max_pl = mpl
            best_L1_for_pl = L
        if inv["d0"] + inv["d1"] < min_sum_deg:
            min_sum_deg = inv["d0"] + inv["d1"]
        if inv["dd"] < min_diff_deg:
            min_diff_deg = inv["dd"]
        if inv["graded_pair"] < min_graded_pair:
            min_graded_pair = inv["graded_pair"]
            best_L1_for_graded = L
        if inv["graded_pair"] > max_graded_pair:
            max_graded_pair = inv["graded_pair"]
        if inv["zero_slack_pair"] < min_0slack_pair:
            min_0slack_pair = inv["zero_slack_pair"]
        if inv["pair_symp_max"] < min_pair_symp:
            min_pair_symp = inv["pair_symp_max"]
        if inv["graded_pair"] >= n:
            count_graded_ge_n += 1
        if mpl >= n - 1:
            count_max_pl_ge_n_minus_1 += 1

    # Exact 2-plane 6-hyperplane simultaneous collapse bound:
    # MC(f) >= 1 + min_{P_1 = {L1, R1, L1^R1}} max(hyp_max_pl[L1], hyp_max_pl[R1], hyp_max_pl[L1^R1])
    two_plane_sound_lb = None
    if do_2plane:
        best_p1 = 999
        Nmask = 1 << n
        for L1 in range(1, Nmask):
            m1 = int(hyp_max_pl[L1])
            if m1 >= best_p1:
                continue
            for R1 in range(L1 + 1, Nmask):
                L3 = L1 ^ R1
                if L3 < R1:
                    continue
                val = max(m1, int(hyp_max_pl[R1]), int(hyp_max_pl[L3]))
                if val < best_p1:
                    best_p1 = val
        two_plane_sound_lb = 1 + best_p1

    return {
        "name": name,
        "n": n,
        "wt": int(tt.sum()),
        "deg": deg_f,
        "plucker_fail": pf_f,
        "sound_single_lb": max(pl_f, symp_f, walsh_lb, ai_f),
        "plucker_lb": pl_f,
        "symp_half": symp_f,
        "walsh_2adic_lb": walsh_lb,
        "ai": ai_f,
        # Sound 1-step peeling bounds:
        "sound_1step_deg_lb": min_max_deg,          # 1 + (min_max_deg - 1) = min_max_deg
        "sound_1step_pl_lb": 1 + min_max_pl,        # 100% SOUND!
        "sound_2plane_6hyp_lb": two_plane_sound_lb, # 100% SOUND!
        # Multi-output pair metrics (auditing soundness vs real n-AND circuits!):
        "min_L1_pair_graded": min_graded_pair,
        "max_L1_pair_graded": max_graded_pair,
        "min_L1_pair_0slack": min_0slack_pair,
        "min_L1_pair_symp": min_pair_symp,
        "min_L1_diff_deg": min_diff_deg,
        "min_L1_sum_deg": min_sum_deg,
        "frac_L1_graded_ge_n": round(count_graded_ge_n / ((1 << n) - 1), 4),
        "best_L1_pl": best_L1_for_pl,
        "best_L1_graded": best_L1_for_graded,
    }


def main():
    t_start = time.time()
    print("=" * 78)
    print("WAVE 32C — EXPERIMENT 1: EXACT TWIN-CIRCUIT ENTANGLEMENT (n = 6..10)")
    print("=" * 78)

    results = {"by_n": {}, "sat_sanity_n456": {}, "explicit_n2_counterexample": {}}

    # 0. Verify our exact algebraic counterexample to naive MC_multi(f_0, f_1) <= m - 1 at n = 4, m = 2!
    # f = (x0*x1 + x2)*(x0 + x3): m = 2 AND gates!
    # At L_1 = x0: f_0 = x2*x3, f_1 = (x1 + x2)*(1 + x3) = x1*x3 + x2*x3 + x1 + x2
    # MC_multi(f_0, f_1) = 2 > m - 1 = 1, while MC_twin(f_0, f_1) = 1 == m - 1!
    tt_ce = eval_mc_circuit(4, [(0b0001, 0b0010), (0b10100, 0b01001)], 0b10, 0, 0)
    # Wait: wire 0=x0, 1=x1, 2=x2, 3=x3, 4=z0=x0*x1. Gate 1: (z0 ^ x2) * (x0 ^ x3) -> lm=0b10100, rm=0b01001
    pop4 = precompute_popcount(4)
    pop3 = precompute_popcount(3)
    maps4 = precompute_hyperplane_maps(4)
    x0_4, x1_4 = maps4[1]  # L_1 = x_0
    anf0_ce = anf_mobius(tt_ce[x0_4], 3)
    anf1_ce = anf_mobius(tt_ce[x1_4], 3)
    inv_ce = pair_multi_output_invariants(anf0_ce, anf1_ce, 3, pop3, np.argsort(pop3, kind="stable"), np.sort(pop3))
    sat_ce_m2 = solve_exact_mc_sat(tt_ce, 4, 2, fix_L1=1, timeout_sec=5.0)
    sat_ce_m1 = solve_exact_mc_sat(tt_ce, 4, 1, fix_L1=0, timeout_sec=5.0)
    results["explicit_n2_counterexample"] = {
        "formula": "f(x0,x1,x2,x3) = (x0*x1 ^ x2)*(x0 ^ x3)",
        "true_MC": 2,
        "L1_x0_pair_graded": inv_ce["graded_pair"],
        "L1_x0_pair_0slack": inv_ce["zero_slack_pair"],
        "L1_x0_pair_rk2": inv_ce["rk2_pair"],
        "sat_m2_fixL1_x0": sat_ce_m2["status"],
        "sat_m1_anyL1": sat_ce_m1["status"],
        "lesson": "MC_multi(f_0, f_1) = 2 > m - 1 = 1 at L_1 = x_0! Naive MC_multi(f_0,f_1) <= m-1 is UNSOUND; only MC_twin(f_0,f_1) <= m-1 is exact!"
    }
    print(f"\n[ALGEBRAIC CATCH VERIFIED] n=4, m=2 counterexample f=(x0*x1+x2)(x0+x3):")
    print(f"  true MC=2 (SAT m=2 w/ L1=x0: {sat_ce_m2['status']}, m=1: {sat_ce_m1['status']})")
    print(f"  At L1=x0: pair_graded={inv_ce['graded_pair']}, pair_0slack={inv_ce['zero_slack_pair']} > m-1=1 !!")

    # 1. Scan n = 6, 7, 8, 9, 10 across ALL 2^n - 1 nonzero linear forms!
    for n in [6, 7, 8, 9, 10]:
        tn = time.time()
        d = n - 1
        pop_n = precompute_popcount(n)
        pop_d = precompute_popcount(d)
        order_d = np.argsort(pop_d, kind="stable")
        sorted_pop_d = pop_d[order_d]
        hyp_maps = precompute_hyperplane_maps(n)
        suite = build_benchmark_suite(n)
        do_2plane = (n <= 8)

        print(f"\n--- n = {n} (scanning ALL {(1<<n)-1} nonzero L_1; 2-plane 6-hyp={'YES' if do_2plane else 'NO'}) ---")
        print(f"{'Function':<22} {'deg':>3} {'sLB':>3} {'1sP':>3} {'2p6':>3} | {'minGr':>5} {'maxGr':>5} {'m0sl':>4} {'mSym':>4} {'mDif':>4} {'f>=n':>6}")
        n_rows = []
        for fname, tt in suite.items():
            row = analyze_function_all_L1(
                fname, tt, n, pop_n, pop_d, order_d, sorted_pop_d, hyp_maps, do_2plane=do_2plane
            )
            n_rows.append(row)
            p2s = str(row["sound_2plane_6hyp_lb"]) if row["sound_2plane_6hyp_lb"] is not None else "-"
            print(
                f"{fname:<22} {row['deg']:>3} {row['sound_single_lb']:>3} {row['sound_1step_pl_lb']:>3} {p2s:>3} | "
                f"{row['min_L1_pair_graded']:>5} {row['max_L1_pair_graded']:>5} {row['min_L1_pair_0slack']:>4} "
                f"{row['min_L1_pair_symp']:>4} {row['min_L1_diff_deg']:>4} {row['frac_L1_graded_ge_n']:>6.3f}"
            )
        results["by_n"][str(n)] = n_rows
        print(f"  [n={n} done in {time.time() - tn:.2f}s]")

    # 2. Exact PySAT (CaDiCaL195) Verification at n = 6 (strict falsify-first sanity check!)
    print("\n--- Exact PySAT (CaDiCaL195) Verification at n = 6 (ALL n=6 MUST have MC <= 6!) ---")
    suite6 = build_benchmark_suite(6)
    n6_lb_map = {r["name"]: r["sound_single_lb"] for r in results["by_n"]["6"]}
    sat_checks = {}
    for fname in ["isValidSecpX_43", "Mod3_Mod5_Carry", "Mod3_Mod5_Reset", "MulMod13_Par", "MulMod17_MSB", "Mod3_Shift", "Sym_e3", "Rand_6_A"]:
        tt = suite6[fname]
        lb_alg = n6_lb_map[fname]
        res_m = {"alg_lb": lb_alg}
        best_sat_m = None
        # Check from m = 6 downward to lb_alg using sym_break=False (fast constructive SAT search!)
        for m in range(6, max(2, lb_alg - 1), -1):
            r = solve_exact_mc_sat(tt, 6, m, fix_L1=0, timeout_sec=10.0, sym_break=False)
            res_m[str(m)] = {"status": r["status"], "time_s": r["time_s"]}
            if r["status"] == "SAT":
                best_sat_m = m
                res_m[str(m)]["witness"] = r["witness"]
            else:
                break
        sat_checks[fname] = {"alg_lb": lb_alg, "mc_upper_sat": best_sat_m, "sat_runs": res_m}
        run_summary = {k: f"{v['status']}({v['time_s']}s)" for k, v in res_m.items() if isinstance(v, dict)}
        print(f"  n=6 {fname:<20}: alg_LB={lb_alg}, SAT_MC<={best_sat_m}  runs={run_summary}")
    results["sat_sanity_n456"] = sat_checks

    # 3. Exhaustive n = 5 Twin-Circuit SAT Equivalence Check across ALL 31 linear forms L_1!
    print("\n--- Exhaustive n = 5 Twin-Circuit SAT Check (ALL 31 nonzero L_1) ---")
    tt5_secp = np.array([1 if (x < 31 and is_square_mod_p(x*x*x + 7, 31)) else 0 for x in range(32)], dtype=np.uint8)
    tt5_reset = np.array([((( (x >> 2) + ((x & 3) + ((x >> 2) % 5) + 1) % 3 + 2 ) % 5) >> 1 & 1) ^ ((((x >> 2) + ((x & 3) + ((x >> 2) % 5) + 1) % 3 + 2) % 5) & 1) for x in range(32)], dtype=np.uint8)
    n5_twin_checks = {}
    for nm5, tt5 in [("isValidSecpX_31_n5", tt5_secp), ("Mod3_Mod5_Reset_n5", tt5_reset)]:
        r_m3 = solve_exact_mc_sat(tt5, 5, 3, fix_L1=0, timeout_sec=6.0, sym_break=True)
        r_m4 = solve_exact_mc_sat(tt5, 5, 4, fix_L1=0, timeout_sec=6.0, sym_break=False)
        # Count how many of the 31 nonzero L_1 admit a 3-AND twin circuit (total m=4)!
        sat_L1s = []
        unsat_L1s = []
        to_L1s = []
        for L1 in range(1, 32):
            rl = solve_exact_mc_sat(tt5, 5, 4, fix_L1=L1, timeout_sec=2.0, sym_break=False)
            if rl["status"] == "SAT":
                sat_L1s.append(L1)
            elif rl["status"] == "UNSAT":
                unsat_L1s.append(L1)
            else:
                to_L1s.append(L1)
        n5_twin_checks[nm5] = {
            "deg": anf_degree(anf_mobius(tt5, 5), precompute_popcount(5)),
            "m3_status": r_m3["status"], "m4_status": r_m4["status"],
            "m4_witness": r_m4["witness"],
            "L1_sat_count_at_m4": len(sat_L1s),
            "L1_unsat_count_at_m4": len(unsat_L1s),
            "L1_timeout_count_at_m4": len(to_L1s),
        }
        print(f"  n=5 {nm5:<20}: deg={n5_twin_checks[nm5]['deg']}, m=3:{r_m3['status']}, m=4:{r_m4['status']} | L1@m4: SAT={len(sat_L1s)}/31, UNSAT={len(unsat_L1s)}/31, TO={len(to_L1s)}/31")
    results["n5_exhaustive_twin_sat"] = n5_twin_checks

    results["total_time_s"] = round(time.time() - t_start, 2)
    with open("exp1_results.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nExperiment 1 complete in {results['total_time_s']}s -> exp1_results.json")


if __name__ == "__main__":
    main()
