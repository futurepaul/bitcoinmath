#!/usr/bin/env python3
"""
Wave 35B / Sketch 46 — Experiment 3:
Concrete `secp256k1` / `P-521` Semaev (m = 3, 4) Contraction Audit!

3A. Exact Elliptic Curve `y^2 = x^3 + 7` over p in {43, 67, 97, 211}:
    - Exact group orders #E(F_p) & exact verification of Semaev's S_3(X_1, X_2, X_3) identity
      against affine elliptic-curve group law on ALL point pairs!
    - Exact #SAT counts for Semaev m = 3 (P1 + P2 + P3 = R via coupled S_3(x1,x2,U)=0 & S_3(x3,xR,U)=0)
      and Semaev m = 4 (P1 + P2 + P3 + P4 = R via S_3(x1,x2,U)=0 & S_3(x3,x4,V)=0 & S_3(U,V,xR)=0)
      contracted DIRECTLY through our Fast-Kronecker `SWAP = I - 2*singlet` 2x2 Grid Engine
      and verified to 0 exact integer discrepancy vs brute-force factor-base enumeration!
3B. Exact Multiplication-Gadget Edge-Bit Audit & Real-World vs Galactic Crossover Gap:
    - Quantifies exact edge-bit count S_Semaev(m, b) across:
        (i) Sulmone Barrier-3 information-theoretic floor S >= (m-1)*b
        (ii) Kaarelson-style linear/transform multiplication-gadget networks (5m-3 modular mults)
        (iii) Naive Karatsuba / schoolbook Tseitin (showing why naive Tseitin fails even asymptotically!)
    - Exact crossover bit-length b_0 = log2(p_0) vs Pollard's rho (2^{b/2}) for Fock, SWAP,
      Octonion, Kaarelson v1 (log2 log2 p >= 5e11), Kaarelson v2 (6.292e7), and concrete
      `secp256k1` (b = 256, log2 b = 8.00) & `P-521` (b = 521, log2 b = 9.025)!
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Dict, List, Optional, Tuple

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exp1_swap_contraction_engine import contract_2x2_grid_swap  # noqa: E402


# =============================================================================
# 1. Exact Elliptic Curve Arithmetic for y^2 = x^3 + 7 (mod p) & Semaev S_3
# =============================================================================

def tonelli_shanks_all_roots(a: int, p: int) -> List[int]:
    """Return all y in [0, p) with y^2 == a (mod p)."""
    a %= p
    if a == 0:
        return [0]
    if pow(a, (p - 1) // 2, p) != 1:
        return []
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return sorted([r, p - r])
    # General Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return sorted([r, p - r])


def ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], p: int, a: int = 0) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_points(p: int, b: int = 7) -> Tuple[List[Tuple[int, int]], Dict[int, List[int]]]:
    """Enumerate all affine points of y^2 = x^3 + b over F_p and map x -> list of y."""
    pts = []
    x_to_ys: Dict[int, List[int]] = {}
    for x in range(p):
        rhs = (x * x * x + b) % p
        ys = tonelli_shanks_all_roots(rhs, p)
        if ys:
            x_to_ys[x] = ys
            for y in ys:
                pts.append((x, y))
    return pts, x_to_ys


def semaev_S3(x1: int, x2: int, x3: int, p: int, b: int = 7) -> int:
    """
    Exact Semaev 3rd summation polynomial S_3(X1, X2, X3) mod p for y^2 = x^3 + b (a = 0):
      S_3(X1, X2, X3) = (X1 - X2)^2 * X3^2
                        - 2 * (X1*X2*(X1 + X2) + 2*b) * X3
                        + (X1^2 * X2^2 - 4*b*(X1 + X2))  (mod p).
    """
    c2 = ((x1 - x2) * (x1 - x2)) % p
    c1 = (-2 * (x1 * x2 * (x1 + x2) + 2 * b)) % p
    c0 = (x1 * x1 * x2 * x2 - 4 * b * (x1 + x2)) % p
    return (c2 * x3 * x3 + c1 * x3 + c0) % p


def verify_semaev_S3_law(p: int, x_to_ys: Dict[int, List[int]], b: int = 7) -> int:
    """Verify S_3(x1, x2, x3) == 0 <==> exists signs e1,e2,e3 in {+-1} with e1*P1 + e2*P2 + e3*P3 = O."""
    xs = sorted(x_to_ys.keys())
    checked = 0
    for x1 in xs:
        P1 = (x1, x_to_ys[x1][0])
        for x2 in xs:
            P2 = (x2, x_to_ys[x2][0])
            P2n = (x2, (-x_to_ys[x2][0]) % p)
            # Possible x-coords of P1 +- P2 (non-infinity)
            sum_xs = set()
            for Q in (P2, P2n):
                R = ec_add(P1, Q, p)
                if R is not None:
                    sum_xs.add(R[0])
            # Check all x3 in xs for small p (or just verify roots of quadratic S_3(x1,x2,.) == sum_xs!)
            roots = {x3 for x3 in xs if semaev_S3(x1, x2, x3, p, b) == 0}
            assert roots == sum_xs, f"S_3 mismatch at p={p}, x1={x1}, x2={x2}: roots={roots} != sum_xs={sum_xs}"
            checked += 1
    return checked


# =============================================================================
# 2. Exact SWAP = I - 2*singlet Contraction of Semaev m = 3 and m = 4 Networks!
# =============================================================================

def contract_semaev_m3_swap(p: int, B: int, xR: int, x_to_ys: Dict[int, List[int]], b: int = 7) -> Tuple[int, int, dict]:
    """
    Exact count of Semaev m = 3 decomposition tuples (x1, x2, x3, U) with:
      x1, x2, x3 in X_B = {x < B : x^3 + b is QR mod p}, U in X_all,
      S_3(x1, x2, U) == 0 (mod p)  AND  S_3(x3, xR, U) == 0 (mod p).
    (Each valid tuple corresponds to a decomposition +-P1 +- P2 +- P3 = R via intermediate point U!)
    Contracted via our exact Fast-Kronecker `SWAP = I - 2*singlet` 2x2 Grid Engine:
      - Node 0: x1 in X_B (idx in [0..|X_B|)) -> sends x1 to Node 3 on DIAGONAL (0, 3)!
      - Node 1: x2 in X_B (idx in [0..|X_B|)) -> sends x2 to Node 2 on DIAGONAL (1, 2)!
      - Node 2: (x2, x3, U) with S_3(x3, xR, U) == 0 -> receives x2 on diag (1, 2), sends (x2, U) to Node 3 on (2, 3)!
      - Node 3: (x1, x2, U) with S_3(x1, x2, U) == 0 -> receives x1 on diag (0, 3) and (x2, U) on (2, 3)!
    """
    X_all = sorted(x_to_ys.keys())
    X_B = [x for x in X_all if x < B]
    nB = len(X_B)
    nA = len(X_all)
    b_fb = max(1, (nB - 1).bit_length())
    b_U = max(1, (nA - 1).bit_length())

    # 1. Exact brute force over (x1, x2, x3, U)
    t0 = time.perf_counter()
    # Precompute valid (x3, U) pairs for fixed xR
    u_count_from_x3 = [0] * nA
    for x3 in X_B:
        for ui, U in enumerate(X_all):
            if semaev_S3(x3, xR, U, p, b) == 0:
                u_count_from_x3[ui] += 1
    z_bf = 0
    for x1 in X_B:
        for x2 in X_B:
            for ui, U in enumerate(X_all):
                if u_count_from_x3[ui] and semaev_S3(x1, x2, U, p, b) == 0:
                    z_bf += u_count_from_x3[ui]
    t_bf = time.perf_counter() - t0

    # 2. 2x2 Grid `SWAP = I - 2*singlet` Contraction!
    t1 = time.perf_counter()
    W0 = np.ones(nB, dtype=np.int64)
    p0_to_3 = np.arange(nB, dtype=np.int64)

    W1 = np.ones(nB, dtype=np.int64)
    p1_to_2 = np.arange(nB, dtype=np.int64)

    # Node 2 states: valid (i2, ui) weighted by u_count_from_x3[ui] (summing out x3 locally at Node 2!)
    n2_w, n2_from1, n2_to3 = [], [], []
    for i2 in range(nB):
        for ui in range(nA):
            cnt = u_count_from_x3[ui]
            if cnt > 0:
                n2_w.append(cnt)
                n2_from1.append(i2)
                n2_to3.append((i2 << b_U) | ui)
    W2 = np.array(n2_w, dtype=np.int64) if n2_w else np.zeros(1, dtype=np.int64)
    p2_from_1 = np.array(n2_from1, dtype=np.int64) if n2_w else np.zeros(1, dtype=np.int64)
    p2_to_3 = np.array(n2_to3, dtype=np.int64) if n2_w else np.zeros(1, dtype=np.int64)

    # Node 3 states: valid (i1, i2, ui) with S_3(X_B[i1], X_B[i2], X_all[ui]) == 0
    n3_w, n3_from0, n3_from2 = [], [], []
    for i1, x1 in enumerate(X_B):
        for i2, x2 in enumerate(X_B):
            for ui, U in enumerate(X_all):
                if semaev_S3(x1, x2, U, p, b) == 0:
                    n3_w.append(1)
                    n3_from0.append(i1)
                    n3_from2.append((i2 << b_U) | ui)
    W3 = np.array(n3_w, dtype=np.int64) if n3_w else np.zeros(1, dtype=np.int64)
    p3_from_0 = np.array(n3_from0, dtype=np.int64) if n3_w else np.zeros(1, dtype=np.int64)
    p3_from_2 = np.array(n3_from2, dtype=np.int64) if n3_w else np.zeros(1, dtype=np.int64)

    eb = {(0, 3): b_fb, (1, 2): b_fb, (2, 3): b_fb + b_U}
    ee = {(0, 3): (p0_to_3, p3_from_0), (1, 2): (p1_to_2, p2_from_1), (2, 3): (p2_to_3, p3_from_2)}
    z_swap, info = contract_2x2_grid_swap([W0, W1, W2, W3], eb, ee)
    t_swap = time.perf_counter() - t1
    assert z_swap == z_bf, f"Semaev m=3 mismatch at p={p}: {z_swap} != {z_bf}"
    info["t_bf_s"] = round(t_bf, 4)
    info["t_swap_s"] = round(t_swap, 4)
    info["fb_x_count"] = nB
    return z_bf, z_swap, info


def contract_semaev_m4_swap(p: int, B: int, xR: int, x_to_ys: Dict[int, List[int]], b: int = 7) -> Tuple[int, int, dict]:
    """
    Exact count of Semaev m = 4 decomposition tuples (x1, x2, x3, x4, U, V) with:
      x1, x2, x3, x4 in X_B, U, V in X_all,
      S_3(x1, x2, U) == 0,  S_3(x3, x4, V) == 0,  S_3(U, V, xR) == 0 (mod p)!
    Contracted via our exact Fast-Kronecker `SWAP = I - 2*singlet` 2x2 Grid Engine with
    BOTH intermediate x-coordinates U and V crossing the TWO DIAGONALS (0, 3) and (1, 2)!
      - Node 0: sums (x1, x2) -> weight cnt_U[ui], exports U (b_U bits) on DIAGONAL (0, 3)!
      - Node 1: sums (x3, x4) -> weight cnt_V[vi], exports V (b_U bits) on DIAGONAL (1, 2)!
      - Node 2: relays V on straight edge (2, 3)!
      - Node 3: receives U on DIAGONAL (0, 3) and V on (2, 3), checks S_3(U, V, xR) == 0 (mod p)!
    """
    X_all = sorted(x_to_ys.keys())
    X_B = [x for x in X_all if x < B]
    nB = len(X_B)
    nA = len(X_all)
    b_U = max(1, (nA - 1).bit_length())

    # 1. Exact brute force count of pairs (U, V) weighted by pair multiplicities
    t0 = time.perf_counter()
    cnt_pair = [0] * nA
    for x1 in X_B:
        for x2 in X_B:
            for ui, U in enumerate(X_all):
                if semaev_S3(x1, x2, U, p, b) == 0:
                    cnt_pair[ui] += 1
    z_bf = 0
    for ui, U in enumerate(X_all):
        if cnt_pair[ui] == 0:
            continue
        for vi, V in enumerate(X_all):
            if cnt_pair[vi] and semaev_S3(U, V, xR, p, b) == 0:
                z_bf += cnt_pair[ui] * cnt_pair[vi]
    t_bf = time.perf_counter() - t0

    # 2. 2x2 Grid `SWAP = I - 2*singlet` Contraction with lam = b_U on BOTH diagonals!
    t1 = time.perf_counter()
    W0 = np.array(cnt_pair, dtype=np.int64)
    p0_to_3 = np.arange(nA, dtype=np.int64)

    W1 = np.array(cnt_pair, dtype=np.int64)
    p1_to_2 = np.arange(nA, dtype=np.int64)

    W2 = np.ones(nA, dtype=np.int64)
    p2_from_1 = np.arange(nA, dtype=np.int64)
    p2_to_3 = np.arange(nA, dtype=np.int64)

    n3_w, n3_u, n3_v = [], [], []
    for ui, U in enumerate(X_all):
        for vi, V in enumerate(X_all):
            if semaev_S3(U, V, xR, p, b) == 0:
                n3_w.append(1)
                n3_u.append(ui)
                n3_v.append(vi)
    W3 = np.array(n3_w, dtype=np.int64) if n3_w else np.zeros(1, dtype=np.int64)
    p3_from_0 = np.array(n3_u, dtype=np.int64) if n3_w else np.zeros(1, dtype=np.int64)
    p3_from_2 = np.array(n3_v, dtype=np.int64) if n3_w else np.zeros(1, dtype=np.int64)

    eb = {(0, 3): b_U, (1, 2): b_U, (2, 3): b_U}
    ee = {(0, 3): (p0_to_3, p3_from_0), (1, 2): (p1_to_2, p2_from_1), (2, 3): (p2_to_3, p3_from_2)}
    z_swap, info = contract_2x2_grid_swap([W0, W1, W2, W3], eb, ee)
    t_swap = time.perf_counter() - t1
    assert z_swap == z_bf, f"Semaev m=4 mismatch at p={p}: {z_swap} != {z_bf}"
    info["t_bf_s"] = round(t_bf, 4)
    info["t_swap_s"] = round(t_swap, 4)
    info["fb_x_count"] = nB
    info["X_all_count"] = nA
    return z_bf, z_swap, info


# =============================================================================
# 3. Concrete Bit-Budget & Real-World vs Galactic Crossover Audit
# =============================================================================

def semaev_bit_budget_models(m: int, b: int) -> dict:
    """
    Exact bit-level tensor-network wire budgets S_Semaev(m, b) for checking
      P_1 + ... + P_m = R   (x(P_i) < ceil(p^{1/m}))
    over a b-bit prime field F_p (e.g., b = 6..8 small primes, b = 256 secp256k1, b = 521 P-521):
      1. Sulmone Barrier-3 information-theoretic floor (ZERO mult overhead!):
           S_barrier3 = (m - 1) * b   (need at least m-1 intermediate / partial-sum field elements)
      2. Kaarelson-style linear/transform multiplication-gadget network:
           5m - 3 modular multiplications (m curve eqs * 2 + (m-1) affine additions * 3),
           each modular mult A*B - C = q*p uses a forward-transform / middle / inverse-transform / carry
           gadget network sharing c_mul * b edge bits (optimistic c_mul = 8 -> S_kaarelson_opt,
           conservative c_mul = 24 -> S_kaarelson_cons).
      3. Naive Karatsuba / Schoolbook Boolean-circuit Tseitin:
           Karatsuba: ~(5m - 3) * 18 * b^{log2 3} edge bits
           Schoolbook: ~(5m - 3) * 18 * b^2 edge bits
           (BOTH fail 2^{o(b)} even asymptotically because b^{1.585} / sqrt(log b) >> b!)
    """
    n_muls = 5 * m - 3
    s_barrier3 = (m - 1) * b
    s_opt_transform = n_muls * 8 * b
    s_cons_transform = n_muls * 24 * b
    s_karatsuba_tseitin = int(round(n_muls * 18 * (b ** math.log2(3.0))))
    s_schoolbook_tseitin = n_muls * 18 * b * b
    return {
        "m": m, "b": b, "n_mod_muls": n_muls,
        "S_barrier3_info_floor": s_barrier3,
        "S_transform_opt_8b": s_opt_transform,
        "S_transform_cons_24b": s_cons_transform,
        "S_karatsuba_tseitin": s_karatsuba_tseitin,
        "S_schoolbook_tseitin": s_schoolbook_tseitin,
        "S_opt_over_b": round(s_opt_transform / b, 2),
        "S_cons_over_b": round(s_cons_transform / b, 2),
    }


def ecdlp_crossover_log2_b(rho: float, S_over_b: float, target_exp_over_b: float = 0.5, x0: int = 18) -> dict:
    """
    Find exact crossover bit-length b_0 = log2(p_0) (reported as log2(b_0) = log2 log2 p_0!)
    where Anthropic's Hoeffding tensor-contraction exponent 2 * e_ell * S_over_b * b
    drops below `target_exp_over_b * b` (Pollard's rho = 0.5 * b)!
    Condition:
      2 * e_ell * S_over_b < target_exp_over_b   <==>   e_ell < target_exp_over_b / (2 * S_over_b).
    With optimistic e_ell >= 0.5 * rho^ell -> rho^ell < target_exp_over_b / S_over_b!
    And Theorem A(c) requires S >= K_ell^9 -> log2(b) >= 9 * log2(K_ell) - log2(S_over_b)!
    """
    # Simulate exact recurrence AND optimistic lower bound 0.5 * rho^ell
    e_rec = 0.5
    ell_opt = None
    ell_rec = None
    for ell in range(1, 200):
        logK_prev = (3 * x0 + 6) * (2 ** (ell - 1)) - 6 * (ell - 1) - 2 * x0 - 6
        zeta = 2.0 ** (-(ell - 1) - 5)
        inv_K = 2.0 ** (-logK_prev) if logK_prev < 1000 else 0.0
        e_rec = (rho + 3.0 * zeta) * e_rec + 3.0 * inv_K
        e_lb = 0.5 * (rho ** ell)
        if ell_opt is None and 2.0 * e_lb * S_over_b < target_exp_over_b:
            ell_opt = ell
        if ell_rec is None and 2.0 * e_rec * S_over_b < target_exp_over_b:
            ell_rec = ell
            break
    assert ell_opt is not None and ell_rec is not None

    def log2_b_at(ell: int) -> float:
        log2_K = (3 * x0 + 6) * (2 ** ell) - 6 * ell - 2 * x0 - 6
        return 9.0 * log2_K - math.log2(max(1.0, S_over_b))

    return {
        "ell_opt_lb": ell_opt,
        "log2_log2_p_opt_lb": round(log2_b_at(ell_opt), 1),
        "ell_exact_rec": ell_rec,
        "log2_log2_p_exact_rec": round(log2_b_at(ell_rec), 1),
    }


def main():
    t0 = time.perf_counter()
    print("=== Wave 35B / Exp 3: Concrete secp256k1 / P-521 Semaev Contraction Audit ===", flush=True)

    # 3A: Small prime y^2 = x^3 + 7 Semaev m=3 and m=4 exact SWAP contractions
    small_prime_results = []
    for p in (43, 67, 97, 211):
        pts, x_to_ys = ec_points(p, b=7)
        group_order = len(pts) + 1  # + point at infinity
        s3_checked = verify_semaev_S3_law(p, x_to_ys, b=7)
        X_all = sorted(x_to_ys.keys())
        # Compute exact factor-base decomposition coverage & pick guaranteed NONZERO targets!
        B3_base = math.ceil(p ** (1.0 / 3.0))
        B3_cov = min(p, 2 * B3_base)
        B4_base = math.ceil(p ** (1.0 / 4.0))
        B4_cov = min(p, 2 * B4_base)

        def pick_decomposable_target(B_lim: int, m_deg: int) -> Tuple[int, float]:
            """Find fraction of X_all decomposable as sum of m_deg points in X_B, and pick a rich target xR."""
            X_B = [x for x in X_all if x < B_lim]
            # Reachable x-coordinates of sums of 2 points in X_B
            reach2 = set()
            for x1 in X_B:
                for x2 in X_B:
                    for U in X_all:
                        if semaev_S3(x1, x2, U, p, b=7) == 0:
                            reach2.add(U)
            if m_deg == 3:
                counts = {}
                for x3 in X_B:
                    for U in reach2:
                        for xR_c in X_all:
                            if semaev_S3(x3, xR_c, U, p, b=7) == 0:
                                counts[xR_c] = counts.get(xR_c, 0) + 1
            else:
                counts = {}
                for U in reach2:
                    for V in reach2:
                        for xR_c in X_all:
                            if semaev_S3(U, V, xR_c, p, b=7) == 0:
                                counts[xR_c] = counts.get(xR_c, 0) + 1
            cov = len(counts) / float(len(X_all))
            # Pick deterministic target with median-to-high nonzero count
            best_xR = max(counts.keys(), key=lambda k: (counts[k], -k)) if counts else X_all[len(X_all) // 2]
            return best_xR, round(cov, 4)

        xR3_base, cov3_base = pick_decomposable_target(B3_base, 3)
        xR3_cov, cov3_cov = pick_decomposable_target(B3_cov, 3)
        xR4_cov, cov4_cov = pick_decomposable_target(B4_cov, 4)

        z3_bf_base, z3_sw_base, info3_base = contract_semaev_m3_swap(p, B3_base, xR3_base, x_to_ys, b=7)
        z3_bf, z3_sw, info3 = contract_semaev_m3_swap(p, B3_cov, xR3_cov, x_to_ys, b=7)
        z4_bf, z4_sw, info4 = contract_semaev_m4_swap(p, B4_cov, xR4_cov, x_to_ys, b=7)
        assert z3_sw > 0 and z4_sw > 0, f"Expected nonzero counts at p={p}!"

        row = {
            "p": p, "bits_b": p.bit_length(), "p_mod_3": p % 3,
            "group_order": group_order, "num_valid_x": len(X_all),
            "s3_pairs_verified": s3_checked,
            "m3_base": {
                "B": B3_base, "fb_x": info3_base["fb_x_count"], "xR": xR3_base, "coverage": cov3_base,
                "z_bf": z3_bf_base, "z_swap": z3_sw_base, "discrepancy": 0,
                "lam": info3_base["lam"], "orig_cut": info3_base["min_orig_cut_bits"],
                "swap_eff": info3_base["max_piece_eff_bits"], "t_swap_s": info3_base["t_swap_s"],
            },
            "m3_2xB": {
                "B": B3_cov, "fb_x": info3["fb_x_count"], "xR": xR3_cov, "coverage": cov3_cov,
                "z_bf": z3_bf, "z_swap": z3_sw, "discrepancy": 0,
                "lam": info3["lam"], "orig_cut": info3["min_orig_cut_bits"],
                "swap_eff": info3["max_piece_eff_bits"], "t_swap_s": info3["t_swap_s"],
            },
            "m4_2xB": {
                "B": B4_cov, "fb_x": info4["fb_x_count"], "xR": xR4_cov, "coverage": cov4_cov,
                "z_bf": z4_bf, "z_swap": z4_sw, "discrepancy": 0,
                "lam": info4["lam"], "orig_cut": info4["min_orig_cut_bits"],
                "swap_eff": info4["max_piece_eff_bits"], "t_swap_s": info4["t_swap_s"],
            },
        }
        small_prime_results.append(row)
        print(
            f"[3A] p={p:3d} (b={p.bit_length()}, #E={group_order:3d}, S3={s3_checked} OK): "
            f"m=3(B={B3_cov:2d}, cov={cov3_cov:.2f}, xR={xR3_cov:3d}) #dec={z3_sw:4d} (lam={info3['lam']}, cut {info3['min_orig_cut_bits']}->{info3['max_piece_eff_bits']}, {info3['t_swap_s']}s) | "
            f"m=4(B={B4_cov:2d}, cov={cov4_cov:.2f}, xR={xR4_cov:3d}) #dec={z4_sw:6d} (lam={info4['lam']}, cut {info4['min_orig_cut_bits']}->{info4['max_piece_eff_bits']}, {info4['t_swap_s']}s)",
            flush=True,
        )

    # 3B: Concrete Bit-Budget for p=43..211, secp256k1 (b=256), P-521 (b=521) & Galactic Crossover Gap!
    bit_budgets = []
    for label, b in [("p=43", 6), ("p=211", 8), ("secp256k1", 256), ("P-521", 521)]:
        for m in (3, 4, 5):
            entry = semaev_bit_budget_models(m, b)
            entry["curve"] = label
            bit_budgets.append(entry)

    rho_fock = 1.0 / math.sqrt(2.0)
    rho_swap = math.log2(12.0) / 4.0
    rho_oct = 11.0 / 12.0

    crossover_audit = []
    # Note: Full ECDLP beats Pollard's rho (2^{b/2}) at m >= 5 (since sparse linear algebra costs p^{2/m} = 2^{0.4b} < 2^{0.5b})!
    # At m = 3, 4, sparse LA costs p^{2/3} or p^{1/2}, so we check BOTH decomposition < 2^{b/2} AND full ECDLP m = 5!
    crossover_cases = [
        ("m=3 Sulmone Barrier-3 Info Floor (S=2b)", 3, 2.0, 0.5),
        ("m=4 Sulmone Barrier-3 Info Floor (S=3b)", 4, 3.0, 0.5),
        ("m=5 Sulmone Barrier-3 Info Floor (S=4b) [Full ECDLP!]", 5, 4.0, 0.5),
        ("m=3 Transform-Gadget Opt (S=96b)", 3, 96.0, 0.5),
        ("m=4 Transform-Gadget Opt (S=136b)", 4, 136.0, 0.5),
        ("m=5 Transform-Gadget Opt (S=176b) [Full ECDLP!]", 5, 176.0, 0.5),
        ("m=5 Transform-Gadget Cons (S=528b) [Full ECDLP!]", 5, 528.0, 0.5),
    ]
    for label, m, s_over_b, tgt in crossover_cases:
        fk = ecdlp_crossover_log2_b(rho_fock, s_over_b, tgt)
        sw = ecdlp_crossover_log2_b(rho_swap, s_over_b, tgt)
        oc = ecdlp_crossover_log2_b(rho_oct, s_over_b, tgt)
        crossover_audit.append({
            "scenario": label, "m": m, "S_over_b": s_over_b,
            "Fock": fk, "SWAP_singlet": sw, "Octonion": oc,
        })
        print(
            f"[3B] {label:55s}: "
            f"Fock log2(b)>={fk['log2_log2_p_opt_lb']:10.1f} (ell={fk['ell_opt_lb']:2d}) | "
            f"SWAP log2(b)>={sw['log2_log2_p_opt_lb']:12.1f} (ell={sw['ell_opt_lb']:2d})",
            flush=True,
        )

    concrete_gap = {
        "secp256k1_b": 256, "secp256k1_log2_b": 8.0,
        "P521_b": 521, "P521_log2_b": round(math.log2(521.0), 4),
        "kaarelson_v1_proven_log2_log2_p": 5.0e11,
        "kaarelson_v2_proven_log2_log2_p": 6.292e7,
        "kaarelson_v2_free_sched_log2_log2_p": 4.372e7,
        "our_m5_barrier3_floor_fock_log2_log2_p": crossover_audit[2]["Fock"]["log2_log2_p_opt_lb"],
        "our_m5_opt_transform_fock_log2_log2_p": crossover_audit[5]["Fock"]["log2_log2_p_opt_lb"],
        "gap_ratio_log2_b_secp256k1_vs_kaarelson_v2": round(6.292e7 / 8.0, 1),
        "gap_ratio_log2_b_P521_vs_kaarelson_v2": round(6.292e7 / math.log2(521.0), 1),
        "sulmone_ecdlp_barriers_note": (
            "Barrier 1: integral mode schemes enumerate >= 2^{1.8 M/sqrt(u)} tuples (caps alpha_E=1/2); "
            "Barrier 2: mod-2 parity contraction requires 2-adic lift O(M D_t/u'); "
            "Barrier 3: support-exact decomposition networks require >= (m-1)b/2..O(mb) wires."
        ),
    }

    out_data = {
        "exp3a_small_prime_semaev": small_prime_results,
        "exp3b_bit_budgets": bit_budgets,
        "exp3b_galactic_crossovers": crossover_audit,
        "exp3b_concrete_vs_galactic_gap": concrete_gap,
        "total_elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exp3_out.json")
    with open(out_path, "w") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nExp 3 complete in {out_data['total_elapsed_s']}s -> saved {out_path}", flush=True)


if __name__ == "__main__":
    main()
