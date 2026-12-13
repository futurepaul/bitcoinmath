#!/usr/bin/env python3
"""
Wave 34B / Sketch 42 — Experiment 1:
Exact Finite-L Schatten-2/4/6 Traces Tr((M_{G,c}^{(L)*} M_{G,c}^{(L)})^k),
4-Cycle Tuple-Category Resonance Decomposition, Non-Backtracking / Weighted Variants,
and 100%-Hensel-Verified Smart n = p Controls.

Covers:
  - Clean 8-prime y^2 = x^3 + 7 ladder: (43,31), (67,79), (79,67), (97,79),
    (211,199), (349,313), (577,613), (991,1009)
  - Matched 8-prime a = -3 (NIST P-521-style) prime-order ladder
  - Matched 100%-Hensel-verified Smart n = p controls (Smart_Phi and Smart_RawXY)
"""

from __future__ import annotations

import json
import math
import os
import time
from collections import defaultdict
from typing import Dict, List, Tuple

import numpy as np


# =============================================================================
# 0. Exact Curve Arithmetic & Smart Z/p^2Z Hensel Lift
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def curve_order(p: int, a: int, b: int) -> int:
    s = 0
    for x in range(p):
        r = (x * x * x + a * x + b) % p
        if r == 0:
            continue
        s += 1 if pow(r, (p - 1) // 2, p) == 1 else -1
    return p + 1 + s


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def enumerate_prime_curve(p: int, a: int, b: int):
    n = curve_order(p, a, b)
    assert is_prime(n), f"Composite order {n} for y^2=x^3+{a}x+{b} mod {p}"
    sq = defaultdict(list)
    for y in range(p):
        sq[(y * y) % p].append(y)
    G = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in sq.get(rhs, []):
            if y != 0:
                G = (x, y)
                break
        if G is not None:
            break
    assert G is not None
    pts = []
    cur = G
    for _ in range(1, n):
        assert cur is not None
        pts.append(cur)
        cur = ec_add(cur, G, a, p)
    assert cur is None and len(pts) == n - 1
    return n, G, pts


def find_prime_a_minus3(p: int) -> Tuple[int, int]:
    a = (-3) % p
    for b in range(1, p):
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        n = curve_order(p, a, b)
        if is_prime(n) and n != p:
            return b, n
    raise RuntimeError(f"No prime-order a=-3 curve found for p={p}")


def find_matched_anomalous(p: int) -> Tuple[int, int]:
    for a in range(1, p):
        for c in range(1, p):
            if (4 * a * a * a + 27 * c * c) % p == 0:
                continue
            if curve_order(p, a, c) == p:
                return a, c
    raise RuntimeError(f"No anomalous curve found for p={p}")


def smart_hensel_lift_phi(p: int, a: int, b: int, G, pts):
    p2 = p * p

    def inv_p2(val):
        val %= p2
        v0 = mod_inv(val % p, p)
        return (v0 * (2 - val * v0)) % p2

    def norm_p2(X, Y, Z):
        X %= p2; Y %= p2; Z %= p2
        if Z % p != 0:
            zi = inv_p2(Z)
            return ((X * zi) % p2, (Y * zi) % p2, 1)
        yi = inv_p2(Y)
        return ((X * yi) % p2, 1, 0)

    def add_p2(P, Q, b_cur):
        X1, Y1, Z1 = P
        X2, Y2, Z2 = Q
        if X1 == 0 and Z1 == 0:
            return Q
        if X2 == 0 and Z2 == 0:
            return P
        if Z1 % p != 0 and Z2 % p != 0:
            x1, y1 = X1, Y1
            x2, y2 = X2, Y2
            if (x1 - x2) % p != 0:
                lam = ((y2 - y1) * inv_p2(x2 - x1)) % p2
                x3 = (lam * lam - x1 - x2) % p2
                y3 = (lam * (x1 - x3) - y1) % p2
                return (x3, y3, 1)
            elif (y1 + y2) % p != 0:
                lam = ((3 * x1 * x1 + a) * inv_p2(2 * y1)) % p2
                x3 = (lam * lam - x1 - x2) % p2
                y3 = (lam * (x1 - x3) - y1) % p2
                return (x3, y3, 1)
        X1X2 = (X1 * X2) % p2; Y1Y2 = (Y1 * Y2) % p2; Z1Z2 = (Z1 * Z2) % p2
        X1Y2 = (X1 * Y2) % p2; X2Y1 = (X2 * Y1) % p2
        X1Z2 = (X1 * Z2) % p2; X2Z1 = (X2 * Z1) % p2
        Y1Z2 = (Y1 * Z2) % p2; Y2Z1 = (Y2 * Z1) % p2
        b3 = (3 * b_cur) % p2
        X3 = (
            (X1Y2 + X2Y1) * (Y1Y2 - a * (X1Z2 + X2Z1) - b3 * Z1Z2)
            - (Y1Z2 + Y2Z1) * (a * X1X2 + b3 * (X1Z2 + X2Z1) - a * a * Z1Z2)
        ) % p2
        Y3 = (
            (3 * X1X2 + a * Z1Z2) * (a * X1X2 + b3 * (X1Z2 + X2Z1) - a * a * Z1Z2)
            + (Y1Y2 + a * (X1Z2 + X2Z1) + b3 * Z1Z2) * (Y1Y2 - a * (X1Z2 + X2Z1) - b3 * Z1Z2)
        ) % p2
        Z3 = (
            (Y1Z2 + Y2Z1) * (Y1Y2 + a * (X1Z2 + X2Z1) + b3 * Z1Z2)
            + (X1Y2 + X2Y1) * (3 * X1X2 + a * Z1Z2)
        ) % p2
        return norm_p2(X3, Y3, Z3)

    def smul_p2(k, P, b_cur):
        R = (0, 1, 0)
        Q = P
        while k > 0:
            if k & 1:
                R = add_p2(R, Q, b_cur)
            Q = add_p2(Q, Q, b_cur)
            k >>= 1
        return R

    def phi_raw(pt, b_cur):
        x0, y0 = pt
        f0 = (y0 * y0 - (x0 * x0 * x0 + a * x0 + b_cur)) % p2
        assert f0 % p == 0
        t = ((-(f0 // p)) * mod_inv((2 * y0) % p, p)) % p
        y_lift = (y0 + t * p) % p2
        pPL = smul_p2(p, (x0, y_lift, 1), b_cur)
        X, Y, Z = pPL
        assert Z % p == 0 and Y % p != 0 and X % p == 0
        return (X // p) % p

    for delta_b in range(p):
        b_try = (b + delta_b * p) % p2
        phiG = phi_raw(G, b_try)
        if phiG != 0:
            phi_map = {}
            inv_phiG = mod_inv(phiG, p)
            for idx, P in enumerate(pts, start=1):
                val = phi_raw(P, b_try)
                assert (val * inv_phiG) % p == idx % p
                phi_map[P] = val
            return phiG, phi_map
    raise RuntimeError(f"Hensel lift failed for p={p}")


# =============================================================================
# 1. Build Signed Shift Operator S_c & Compute Finite-L Schatten Traces
# =============================================================================

def build_S_c(p: int, n: int, pts, c: int = 1, mode: str = "y_even") -> np.ndarray:
    x_to_pts = defaultdict(list)
    s_of_k = np.zeros(n, dtype=np.float64)
    for k, (x, y) in enumerate(pts, start=1):
        if mode == "y_even":
            sgn = 1.0 if (y % 2 == 0) else -1.0
        elif mode == "qr":
            sgn = 1.0 if pow(y, (p - 1) // 2, p) == 1 else -1.0
        elif mode == "unsigned":
            sgn = 1.0
        else:
            raise ValueError(mode)
        s_of_k[k] = sgn
        x_to_pts[x].append((k, sgn))
    S = np.zeros((n, n), dtype=np.float64)
    for k1, (x1, _y1) in enumerate(pts, start=1):
        x2 = (x1 + c) % p
        s1 = s_of_k[k1]
        for k2, s2 in x_to_pts.get(x2, []):
            S[k1, k2] = s1 * s2
    return S


def build_smart_phi_S_c(p: int, phiG: int, c: int = 1) -> np.ndarray:
    """In phi-coordinate (full Z/pZ\\{0}), S_c shifts k -> k + c * phi(G)^{-1} mod p."""
    delta0 = (c * mod_inv(phiG, p)) % p
    S = np.zeros((p, p), dtype=np.float64)
    for k1 in range(1, p):
        k2 = (k1 + delta0) % p
        if k2 != 0:
            S[k1, k2] = 1.0
    return S


def schatten_sweep(S: np.ndarray, L_vals: List[int]) -> List[Dict]:
    n = S.shape[0]
    res = []
    # Also compute exact circulant L=n via FFT on diagonals (instant for all n!)
    m_c = np.zeros(n, dtype=np.float64)
    rows, cols = np.nonzero(S)
    for r, col in zip(rows, cols):
        m_c[(col - r) % n] += S[r, col] / n
    eigs = np.abs(np.fft.fft(m_c))
    circ_entry = {
        "L": n,
        "opNorm": round(float(np.max(eigs)), 6),
        "tr2": round(float(np.sum(eigs ** 2)), 6),
        "tr4": round(float(np.sum(eigs ** 4)), 8),
        "tr6": round(float(np.sum(eigs ** 6)), 10),
        "tr4_times_L2_over_n": round(float(np.sum(eigs ** 4) * n), 4),
        "tr6_times_L3_over_n": round(float(np.sum(eigs ** 6) * (n ** 2)), 4),
        "tr4_root4": round(float(np.sum(eigs ** 4) ** 0.25), 6),
        "tr6_root6": round(float(np.sum(eigs ** 6) ** (1.0 / 6.0)), 6),
    }

    finite_Ls = sorted(L for L in set(L_vals) if 1 <= L < n)
    if finite_Ls:
        max_L = max(finite_Ls)
        L_set = set(finite_Ls)
        cur_sum = np.zeros((n, n), dtype=np.float64)
        for j in range(max_L):
            if j == 0:
                cur_sum += S
            else:
                cur_sum += np.roll(np.roll(S, -j, axis=0), -j, axis=1)
            cur_L = j + 1
            if cur_L in L_set:
                M_L = cur_sum / cur_L
                sv = np.linalg.svd(M_L, compute_uv=False)
                tr2 = float(np.sum(sv ** 2))
                tr4 = float(np.sum(sv ** 4))
                tr6 = float(np.sum(sv ** 6))
                op = float(sv[0])
                res.append({
                    "L": cur_L,
                    "opNorm": round(op, 6),
                    "opNorm_times_sqrtL": round(op * math.sqrt(cur_L), 4),
                    "tr2": round(tr2, 6),
                    "tr2_times_L_over_n": round(tr2 * cur_L / n, 4),
                    "tr4": round(tr4, 8),
                    "tr4_times_L2_over_n": round(tr4 * (cur_L ** 2) / n, 4),
                    "tr4_root4": round(tr4 ** 0.25, 6),
                    "tr6": round(tr6, 10),
                    "tr6_times_L3_over_n": round(tr6 * (cur_L ** 3) / n, 4),
                    "tr6_root6": round(tr6 ** (1.0 / 6.0), 6),
                })
    res.append(circ_entry)
    return res


def decompose_schatten4_tuples(S: np.ndarray, L: int) -> Dict:
    """
    Exact integer decomposition of L^4 * Tr((M_L^* M_L)^2) = sum_{j1,j2,j3,j4} Tr(U_j1^* U_j2 U_j3^* U_j4)
    by tuple category:
      - all_eq: j1 = j2 = j3 = j4 (L tuples)
      - diag_pair: (j1 = j2 and j3 = j4) or (j2 = j3 and j4 = j1), excluding all_eq (2 L (L - 1) tuples)
      - one_zero: exactly one of d1, d2, d3, d4 is 0
      - res_d1_neg_d3: d1, d2, d3, d4 != 0 AND d1 + d3 = 0 (i.e. j1 + j3 = j2 + j4!)
      - j1_eq_j3_or_j2_eq_j4: d1, d2, d3, d4 != 0, d1 + d3 != 0, and (j1 = j3 or j2 = j4)
      - generic: all remaining 4-tuples
    Uses exact int64 matrix products so every integer sum is 100% exact!
    """
    S_int = np.rint(S).astype(np.int64)
    Us = [np.roll(np.roll(S_int, -j, axis=0), -j, axis=1) for j in range(L)]
    Gs = [[Us[a].T @ Us[b] for b in range(L)] for a in range(L)]
    cats = {
        "all_eq": [0, 0, 0, 0],
        "diag_pair": [0, 0, 0, 0],
        "one_zero": [0, 0, 0, 0],
        "res_d1_neg_d3": [0, 0, 0, 0],
        "j1_eq_j3_or_j2_eq_j4": [0, 0, 0, 0],
        "generic": [0, 0, 0, 0],
    }
    for j1 in range(L):
        for j2 in range(L):
            d1 = j1 - j2
            G12 = Gs[j1][j2]
            for j3 in range(L):
                d2 = j2 - j3
                for j4 in range(L):
                    d3 = j3 - j4
                    d4 = j4 - j1
                    tr = int(np.sum(G12 * Gs[j4][j3]))
                    if (d1 == 0 and d3 == 0) or (d2 == 0 and d4 == 0):
                        cat = "all_eq" if (d1 == 0 and d2 == 0) else "diag_pair"
                    elif d1 == 0 or d2 == 0 or d3 == 0 or d4 == 0:
                        cat = "one_zero"
                    elif d1 + d3 == 0:
                        cat = "res_d1_neg_d3"
                    elif j1 == j3 or j2 == j4:
                        cat = "j1_eq_j3_or_j2_eq_j4"
                    else:
                        cat = "generic"
                    c = cats[cat]
                    c[0] += 1
                    c[1] += tr
                    c[2] += abs(tr)
                    if abs(tr) > c[3]:
                        c[3] = abs(tr)
    # Cross-check exact total against (sum Us)^T (sum Us) squared trace!
    M_sum = sum(Us)
    G_sum = M_sum.T @ M_sum
    exact_tot = int(np.sum(G_sum * G_sum))
    cat_tot = sum(v[1] for v in cats.values())
    assert exact_tot == cat_tot, f"Exact integer trace mismatch: {exact_tot} vs {cat_tot}"
    out = {"L": L, "L4": L ** 4, "exact_L4_tr4": exact_tot, "categories": {}}
    for k, (cnt, sval, sabs, mabs) in cats.items():
        out["categories"][k] = {
            "count": cnt,
            "signed_sum": sval,
            "abs_sum": sabs,
            "max_abs": mabs,
            "signed_over_L4": round(sval / (L ** 4), 6),
            "abs_over_L4": round(sabs / (L ** 4), 6),
            "mean_signed": round(sval / cnt, 4) if cnt else 0.0,
            "mean_abs": round(sabs / cnt, 4) if cnt else 0.0,
        }
    return out


def test_weighted_finite_L_variants(S: np.ndarray, L: int) -> Dict:
    """
    Test whether alternative finite-L weightings (signed Legendre/alternating weights,
    prime-shift subset, or diagonal-subtracted Gram) bypass the Theta(1) triangle-inequality wall.
    """
    n = S.shape[0]
    S_int = np.rint(S).astype(np.int64)
    # 1. Uniform weights w_j = 1/L
    # 2. Alternating weights w_j = (-1)^j / L  (still has |w_j| = 1/L!)
    # 3. Prime-shift weights (shifts at prime j <= L, normalized by #primes)
    # 4. Non-backtracking / diagonal-subtracted Gram: H = M^* M - (1/L^2) sum_j U_j^* U_j
    Us = [np.roll(np.roll(S, -j, axis=0), -j, axis=1) for j in range(L)]
    M_unif = sum(Us) / L
    M_alt = sum(((-1.0 if j % 2 else 1.0) * Us[j]) for j in range(L)) / L
    primes_L = [j for j in range(2, L) if is_prime(j)]
    M_prime = sum(Us[j] for j in primes_L) / max(1, len(primes_L))

    diag_gram = sum(U.T @ U for U in Us) / (L * L)
    H_off = (M_unif.T @ M_unif) - diag_gram
    sv_u = np.linalg.svd(M_unif, compute_uv=False)
    sv_a = np.linalg.svd(M_alt, compute_uv=False)
    sv_p = np.linalg.svd(M_prime, compute_uv=False)
    ev_off = np.linalg.eigvalsh(H_off)

    # Check triangle-inequality abs sum for alternating weights too:
    # Since |w_{j1} w_{j2} w_{j3} w_{j4}| = 1/L^4 identically for ANY unit-modulus weights w_j,
    # the triangle-inequality sum sum |w_{j1} w_{j2} w_{j3} w_{j4} Tr(...)| is IDENTICAL!
    return {
        "L": L,
        "uniform": {"op": round(float(sv_u[0]), 5), "tr4": round(float(np.sum(sv_u ** 4)), 6)},
        "alternating": {"op": round(float(sv_a[0]), 5), "tr4": round(float(np.sum(sv_a ** 4)), 6)},
        "prime_shifts": {
            "num_primes": len(primes_L),
            "op": round(float(sv_p[0]), 5),
            "tr4": round(float(np.sum(sv_p ** 4)), 6),
        },
        "diag_subtracted_gram_H_off": {
            "opNorm_H_off": round(float(np.max(np.abs(ev_off))), 5),
            "tr_H_off_sq": round(float(np.sum(ev_off ** 2)), 6),
            "tr_M_star_M_sq": round(float(np.sum(sv_u ** 4)), 6),
        },
    }


def main():
    t0 = time.time()
    clean_primes = [43, 67, 79, 97, 211, 349, 577, 991]
    print("=" * 80)
    print("WAVE 34B EXP 1 — Finite-L Schatten-2/4/6 Traces & 4-Cycle Resonance Anatomy")
    print("=" * 80, flush=True)

    secp_ladder = []
    p521_ladder = []
    smart_ladder = []
    decomp_records = []
    variant_records = []
    exact_witnesses = []

    for p in clean_primes:
        # 1. y^2 = x^3 + 7
        n, G, pts = enumerate_prime_curve(p, 0, 7)
        S_ev = build_S_c(p, n, pts, c=1, mode="y_even")
        L_vals = [1, 2, 4, 8, 16, 32, 64] if p <= 577 else [1, 2, 4, 8, 16]
        if p <= 349:
            L_vals = sorted(set(L_vals + [int(round(math.sqrt(n))), int(round(n ** (2.0 / 3.0)))]))
        sw_secp = schatten_sweep(S_ev, L_vals)
        secp_ladder.append({"p": p, "n": n, "a": 0, "b": 7, "G": list(G), "sweep": sw_secp})

        # 2. a = -3 (P-521 style)
        b_m3, n_m3 = find_prime_a_minus3(p)
        n_m3_chk, G_m3, pts_m3 = enumerate_prime_curve(p, (-3) % p, b_m3)
        assert n_m3_chk == n_m3
        S_m3 = build_S_c(p, n_m3, pts_m3, c=1, mode="y_even")
        sw_m3 = schatten_sweep(S_m3, L_vals)
        p521_ladder.append({"p": p, "n": n_m3, "a": -3, "b": b_m3, "G": list(G_m3), "sweep": sw_m3})

        # 3. 100%-Hensel-verified Smart n = p control
        a_an, c_an = find_matched_anomalous(p)
        n_an, G_an, pts_an = enumerate_prime_curve(p, a_an, c_an)
        assert n_an == p
        phiG, _phi_map = smart_hensel_lift_phi(p, a_an, c_an, G_an, pts_an)
        S_sphi = build_smart_phi_S_c(p, phiG, c=1)
        S_sraw = build_S_c(p, p, pts_an, c=1, mode="y_even")
        sw_sphi = schatten_sweep(S_sphi, [1, 4, 16])
        sw_sraw = schatten_sweep(S_sraw, [1, 4, 16])
        smart_ladder.append({
            "p": p, "anom_a": a_an, "anom_c": c_an, "G_anom": list(G_an), "smart_phiG": phiG,
            "smart_phi_sweep": sw_sphi, "smart_raw_sweep": sw_sraw,
        })

        # Print summary line
        s16 = [r for r in sw_secp if r["L"] == 16][0]
        sc = sw_secp[-1]
        m16 = [r for r in sw_m3 if r["L"] == 16][0]
        sp16 = [r for r in sw_sphi if r["L"] == 16][0]
        print(
            f"  p={p:3d} (n={n:4d}, n_-3={n_m3:4d}) | "
            f"L=16 tr4*L^2/n: secp={s16['tr4_times_L2_over_n']:5.2f}, a=-3={m16['tr4_times_L2_over_n']:5.2f}, "
            f"SmartPhi={sp16['tr4_times_L2_over_n']:7.1f} | "
            f"L=n tr4*n: secp={sc['tr4_times_L2_over_n']:4.2f}, SmartPhi={sw_sphi[-1]['tr4_times_L2_over_n']:7.1f}",
            flush=True,
        )

        # 4. Exact integer tuple decomposition for p <= 349 at L = 12 (and L = 16 for p = 79, 97)
        if p <= 349:
            L_dec = 12
            dec_secp = decompose_schatten4_tuples(S_ev, L_dec)
            dec_m3 = decompose_schatten4_tuples(S_m3, L_dec)
            dec_sphi = decompose_schatten4_tuples(S_sphi, L_dec)
            drec = {
                "p": p, "n": n, "n_m3": n_m3, "L": L_dec,
                "secp": dec_secp, "p521_m3": dec_m3, "smart_phi": dec_sphi,
            }
            if p % 4 == 3:
                S_qr = build_S_c(p, n, pts, c=1, mode="qr")
                drec["secp_qr"] = decompose_schatten4_tuples(S_qr, L_dec)
            decomp_records.append(drec)
            gc = dec_secp["categories"]["generic"]
            rc = dec_secp["categories"]["res_d1_neg_d3"]
            dc = dec_secp["categories"]["diag_pair"]
            print(
                f"    [Decomp L={L_dec}] diag/L^4={dc['signed_over_L4']:.4f} | "
                f"res(j1+j3=j2+j4): mean={rc['mean_signed']:+.3f} abs_mean={rc['mean_abs']:.3f} max={rc['max_abs']} | "
                f"generic: signed/L^4={gc['signed_over_L4']:+.4f} vs abs/L^4={gc['abs_over_L4']:.4f} (mean|tr|={gc['mean_abs']:.3f}, max={gc['max_abs']})",
                flush=True,
            )

        # 5. Weighted/non-backtracking finite-L variants
        if p in (79, 211, 349):
            variant_records.append({
                "p": p, "n": n,
                "variants": [test_weighted_finite_L_variants(S_ev, Lv) for Lv in (8, 16, 32)],
            })

        # 6. Exact witnesses for pure-stdlib verifier (p = 43, 67, 79 at L = 4, 6)
        if p in (43, 67, 79):
            w_secp = decompose_schatten4_tuples(S_ev, 6)
            w_m3 = decompose_schatten4_tuples(S_m3, 6)
            w_sphi = decompose_schatten4_tuples(S_sphi, 6)
            exact_witnesses.append({
                "p": p, "n": n, "G": list(G),
                "a_m3": -3, "b_m3": b_m3, "n_m3": n_m3, "G_m3": list(G_m3),
                "anom_a": a_an, "anom_c": c_an, "G_anom": list(G_an), "smart_phiG": phiG,
                "L": 6,
                "secp_L4_tr4": w_secp["exact_L4_tr4"],
                "secp_cats": {k: [v["count"], v["signed_sum"], v["abs_sum"], v["max_abs"]] for k, v in w_secp["categories"].items()},
                "m3_L4_tr4": w_m3["exact_L4_tr4"],
                "smart_phi_L4_tr4": w_sphi["exact_L4_tr4"],
            })

    out = {
        "meta": {"experiment": "exp1_finite_L_schatten_and_resonance", "elapsed_s": round(time.time() - t0, 2)},
        "secp_ladder": secp_ladder,
        "p521_m3_ladder": p521_ladder,
        "smart_ladder": smart_ladder,
        "tuple_decompositions": decomp_records,
        "weighted_variants": variant_records,
        "exact_witnesses": exact_witnesses,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp1_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, separators=(",", ":"))
    print(f"\nExp 1 complete in {out['meta']['elapsed_s']}s -> {out_path} ({os.path.getsize(out_path)/1024:.1f} KB)")


if __name__ == "__main__":
    main()
