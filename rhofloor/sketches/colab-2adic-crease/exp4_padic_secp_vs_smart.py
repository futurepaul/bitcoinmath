#!/usr/bin/env python3
"""
Wave 32A / Sketch 34 — Experiment 4: Direct secp256k1 Crossover (p-Adic & 2-Adic SNF Torsion vs. Smart n = p)
=============================================================================================================
On our clean prime-order ladder p in {43, 67, 79, 97} (y^2 = x^3 + 7 with prime orders n = 31, 79, 67, 79,
paired with 100%-Hensel-verified Smart n = p anomalous curves across ALL THREE regimes:
  - Regime 1: Smart_RawXY        (raw x-coordinate on anomalous curve E_anom, n = p)
  - Regime 2: Smart_Phi_Full & Smart_Phi_Mask50         (Hensel Z/p^2Z phi-coordinate)
  - Regime 3: Smart_Phi_QuadMix_Full & Smart_Phi_QuadMix_Mask50  (quadratic-phase phi-coordinate)
  - Control:  Rand_Matched       (random scalar on Secp's exact valid-x mask)
):
Computes EXACT 2-adic SNF torsion (tor_2 = rk_Q - rk_{F_2}), p-adic SNF torsion (tor_p = rk_Q - rk_{F_p}),
AND n-adic SNF torsion (tor_n = rk_Q - rk_{F_n}) with big-prime rank cross-checks & arbitrary-precision
Python fallback on:
  1. lsb(k(x)) in {0, 1}          (square split X x X, additive shift p x p, diff p x (p-1))
  2. isValidSecpX(x) in {0, 1}    (square split X x X, additive shift p x p, diff p x (p-1))
  3. Lifted scalar k(x) in 0..n-1 (square split X x X, additive shift p x p)
  4. Difference matrix D_k[x, c] = k((x + c) mod p) - k(x)  (full p x (p-1) & square-split shift-1)
  5. Auxiliary full-curve negation/secant check (clearly separated from x-only matrices!).

Run strictly on Google Colab (session w32a-torsion):
  colab exec -s w32a-torsion --timeout 600 -f sketches/colab-2adic-crease/exp4_padic_secp_vs_smart.py
"""

from __future__ import annotations

import collections
import ctypes
import json
import math
import os
import random
import subprocess
import tempfile
import time
from collections import defaultdict
from typing import Dict, List, Sequence, Tuple

import numpy as np


# =============================================================================
# 1. Exact Number Theory, Prime Curves, & 100%-Verified Smart Z/p^2Z Hensel Lift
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
    pt_to_k = {}
    cur = G
    for k in range(1, n):
        assert cur is not None
        pts.append(cur)
        pt_to_k[cur] = k
        cur = ec_add(cur, G, a, p)
    assert cur is None and len(pts) == n - 1
    return n, G, pts, pt_to_k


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
        X1, Y1, Z1 = P; X2, Y2, Z2 = Q
        if X1 == 0 and Z1 == 0:
            return Q
        if X2 == 0 and Z2 == 0:
            return P
        if Z1 % p != 0 and Z2 % p != 0:
            x1, y1 = X1, Y1; x2, y2 = X2, Y2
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
        X3 = ((X1Y2 + X2Y1) * (Y1Y2 - a * (X1Z2 + X2Z1) - b3 * Z1Z2)
              - (Y1Z2 + Y2Z1) * (a * X1X2 + b3 * (X1Z2 + X2Z1) - a * a * Z1Z2)) % p2
        Y3 = ((3 * X1X2 + a * Z1Z2) * (a * X1X2 + b3 * (X1Z2 + X2Z1) - a * a * Z1Z2)
              + (Y1Y2 + a * (X1Z2 + X2Z1) + b3 * Z1Z2) * (Y1Y2 - a * (X1Z2 + X2Z1) - b3 * Z1Z2)) % p2
        Z3 = ((Y1Z2 + Y2Z1) * (Y1Y2 + a * (X1Z2 + X2Z1) + b3 * Z1Z2)
              + (X1Y2 + X2Y1) * (3 * X1X2 + a * Z1Z2)) % p2
        return norm_p2(X3, Y3, Z3)

    def smul_p2(k, P, b_cur):
        R = (0, 1, 0); Q = P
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
# 2. Exact C + Arbitrary-Precision Python p-Adic SNF Engine (100% Certified!)
# =============================================================================

C_SNF_SRC = r"""
#include <stdint.h>
#include <stdlib.h>

typedef unsigned __int128 u128;

static inline uint64_t mod_mul(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)mod);
}

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t mod) {
    uint64_t r = 1 % mod;
    a %= mod;
    while (e > 0) {
        if (e & 1ULL) r = mod_mul(r, a, mod);
        a = mod_mul(a, a, mod);
        e >>= 1;
    }
    return r;
}

static uint64_t mod_inv_general(uint64_t a, uint64_t mod) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)mod, newr = (int64_t)(a % mod);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp_t = t - q * newt; t = newt; newt = tmp_t;
        int64_t tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (r != 1) return 0;
    if (t < 0) t += (int64_t)mod;
    return (uint64_t)t;
}

int rank_mod_mersenne61(const int64_t *mat, int R, int C) {
    const uint64_t P = 2305843009213693951ULL;
    int transpose = (R > C);
    int nr = transpose ? C : R;
    int nc = transpose ? R : C;
    uint64_t *A = (uint64_t *)malloc((size_t)nr * (size_t)nc * sizeof(uint64_t));
    if (!A) return -1;
    for (int r = 0; r < nr; ++r) {
        for (int c = 0; c < nc; ++c) {
            int64_t v = transpose ? mat[(size_t)c * (size_t)C + (size_t)r]
                                  : mat[(size_t)r * (size_t)C + (size_t)c];
            int64_t rem = v % (int64_t)P;
            if (rem < 0) rem += (int64_t)P;
            A[(size_t)r * (size_t)nc + (size_t)c] = (uint64_t)rem;
        }
    }
    int rank = 0;
    for (int c = 0; c < nc && rank < nr; ++c) {
        int piv = -1;
        for (int r = rank; r < nr; ++r) {
            if (A[(size_t)r * (size_t)nc + (size_t)c] != 0) { piv = r; break; }
        }
        if (piv == -1) continue;
        if (piv != rank) {
            uint64_t *r1 = A + (size_t)rank * (size_t)nc;
            uint64_t *r2 = A + (size_t)piv * (size_t)nc;
            for (int j = c; j < nc; ++j) {
                uint64_t tmp = r1[j]; r1[j] = r2[j]; r2[j] = tmp;
            }
        }
        uint64_t *rp = A + (size_t)rank * (size_t)nc;
        uint64_t inv = mod_pow(rp[c], P - 2, P);
        for (int j = c; j < nc; ++j) rp[j] = mod_mul(rp[j], inv, P);
        for (int r = rank + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t f = rr[c];
            if (f != 0) {
                for (int j = c; j < nc; ++j) {
                    uint64_t sub = mod_mul(f, rp[j], P);
                    rr[j] = (rr[j] >= sub) ? (rr[j] - sub) : (rr[j] + P - sub);
                }
            }
        }
        rank++;
    }
    free(A);
    return rank;
}

int snf_padic_c(const int64_t *mat, int R, int C, uint64_t p, int K, int *out_vals) {
    uint64_t p_pows[64];
    p_pows[0] = 1;
    for (int i = 1; i <= K; ++i) p_pows[i] = p_pows[i - 1] * p;
    uint64_t MOD = p_pows[K];

    int transpose = (R > C);
    int nr = transpose ? C : R;
    int nc = transpose ? R : C;
    uint64_t *A = (uint64_t *)malloc((size_t)nr * (size_t)nc * sizeof(uint64_t));
    if (!A) return -1;
    for (int r = 0; r < nr; ++r) {
        for (int c = 0; c < nc; ++c) {
            int64_t v = transpose ? mat[(size_t)c * (size_t)C + (size_t)r]
                                  : mat[(size_t)r * (size_t)C + (size_t)c];
            int64_t rem = v % (int64_t)MOD;
            if (rem < 0) rem += (int64_t)MOD;
            A[(size_t)r * (size_t)nc + (size_t)c] = (uint64_t)rem;
        }
    }
    int nvals = 0;
    for (int t = 0; t < nr && t < nc; ++t) {
        int best_v = K + 1, br = -1, bc = -1;
        for (int r = t; r < nr; ++r) {
            uint64_t *row = A + (size_t)r * (size_t)nc;
            for (int c = t; c < nc; ++c) {
                uint64_t x = row[c];
                if (x) {
                    int v = 0;
                    if (p == 2) {
                        v = __builtin_ctzll(x);
                    } else {
                        while (x % p == 0) { x /= p; v++; }
                    }
                    if (v < best_v) {
                        best_v = v; br = r; bc = c;
                        if (best_v == 0) break;
                    }
                }
            }
            if (best_v == 0) break;
        }
        if (br == -1) break;
        if (br != t) {
            uint64_t *r1 = A + (size_t)t * (size_t)nc;
            uint64_t *r2 = A + (size_t)br * (size_t)nc;
            for (int c = t; c < nc; ++c) {
                uint64_t tmp = r1[c]; r1[c] = r2[c]; r2[c] = tmp;
            }
        }
        if (bc != t) {
            for (int r = t; r < nr; ++r) {
                uint64_t *row = A + (size_t)r * (size_t)nc;
                uint64_t tmp = row[t]; row[t] = row[bc]; row[bc] = tmp;
            }
        }
        uint64_t *rt = A + (size_t)t * (size_t)nc;
        uint64_t piv = rt[t];
        int v = best_v;
        out_vals[nvals++] = v;
        uint64_t pv = p_pows[v];
        uint64_t u = piv / pv;
        if (u != 1ULL) {
            uint64_t u_inv = mod_inv_general(u, MOD);
            for (int c = t; c < nc; ++c) {
                rt[c] = mod_mul(rt[c], u_inv, MOD);
            }
        }
        for (int r = t + 1; r < nr; ++r) {
            uint64_t *rr = A + (size_t)r * (size_t)nc;
            uint64_t x = rr[t];
            if (x) {
                uint64_t q = x / pv;
                for (int c = t; c < nc; ++c) {
                    uint64_t sub = mod_mul(q, rt[c], MOD);
                    rr[c] = (rr[c] >= sub) ? (rr[c] - sub) : (rr[c] + MOD - sub);
                }
            }
        }
    }
    free(A);
    return nvals;
}
"""


def compile_snf_lib():
    tmp = tempfile.mkdtemp(prefix="snf_exp4_")
    c_path = os.path.join(tmp, "snf.c")
    so_path = os.path.join(tmp, "snf.so")
    with open(c_path, "w") as f:
        f.write(C_SNF_SRC)
    subprocess.check_call(["gcc", "-O3", "-shared", "-fPIC", c_path, "-o", so_path])
    lib = ctypes.CDLL(so_path)
    i64p = ctypes.POINTER(ctypes.c_int64)
    ip = ctypes.POINTER(ctypes.c_int)
    lib.rank_mod_mersenne61.argtypes = [i64p, ctypes.c_int, ctypes.c_int]
    lib.rank_mod_mersenne61.restype = ctypes.c_int
    lib.snf_padic_c.argtypes = [i64p, ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_int, ip]
    lib.snf_padic_c.restype = ctypes.c_int
    return lib


def snf_padic_python_bigint(M: np.ndarray, p: int, K: int = 30) -> List[int]:
    """Arbitrary-precision Python exact p-adic SNF fallback (handles valuations >= K_c safely!)."""
    MOD = p ** K
    p_pows = [p ** i for i in range(K + 1)]
    A_np = M if M.shape[0] <= M.shape[1] else M.T
    R, C = A_np.shape
    A = [[int(A_np[r, c]) % MOD for c in range(C)] for r in range(R)]
    vals: List[int] = []
    for t in range(min(R, C)):
        best_v = K + 1; br, bc = -1, -1
        for r in range(t, R):
            row = A[r]
            for c in range(t, C):
                x = row[c]
                if x:
                    v = 0
                    while x % p == 0:
                        x //= p
                        v += 1
                    if v < best_v:
                        best_v = v; br, bc = r, c
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if br == -1:
            break
        if br != t:
            A[t], A[br] = A[br], A[t]
        if bc != t:
            for r in range(t, R):
                A[r][t], A[r][bc] = A[r][bc], A[r][t]
        piv = A[t][t]; v = best_v
        vals.append(v)
        pv = p_pows[v]
        u = piv // pv
        if u != 1:
            u_inv = pow(u, -1, MOD)
            rt = A[t]
            for c in range(t, C):
                rt[c] = (rt[c] * u_inv) % MOD
        rt = A[t]
        for r in range(t + 1, R):
            x = A[r][t]
            if x:
                q = x // pv
                rr = A[r]
                for c in range(t, C):
                    rr[c] = (rr[c] - q * rt[c]) % MOD
    return vals


def exact_padic_snf(lib, M: np.ndarray, q_prime: int) -> Dict[str, object]:
    """Compute 100%-certified exact q-adic SNF valuations cross-checked against Mersenne-61 rank."""
    D = np.ascontiguousarray(M, dtype=np.int64)
    R, C = D.shape
    if R == 0 or C == 0 or not np.any(D):
        return {"rk_Fq": 0, "rk_Q": 0, "tor_q": 0, "sum_vq": 0, "max_vq": -1, "vq_hist": {}}
    ptr = D.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    rk_p = lib.rank_mod_mersenne61(ptr, R, C)
    # Choose largest K with q_prime^K < 2^60
    K = 1
    while (q_prime ** (K + 1)) < (1 << 60) and K < 59:
        K += 1
    mmin = min(R, C)
    buf = (ctypes.c_int * mmin)()
    nv = lib.snf_padic_c(ptr, R, C, q_prime, K, buf)
    vals = [buf[i] for i in range(nv)]
    if nv != rk_p or (vals and max(vals) >= K - 1):
        # Escalate to arbitrary-precision Python big-int SNF!
        K_big = max(30, K * 3)
        vals = snf_padic_python_bigint(D, q_prime, K=K_big)
        assert len(vals) == rk_p, f"Big-int SNF rank mismatch q={q_prime}: {len(vals)} vs {rk_p}"
    rk_fq = sum(1 for v in vals if v == 0)
    return {
        "rk_Fq": rk_fq,
        "rk_Q": len(vals),
        "tor_q": len(vals) - rk_fq,
        "sum_vq": sum(vals),
        "max_vq": max(vals) if vals else -1,
        "vq_hist": dict(sorted(collections.Counter(vals).items())),
    }


def analyze_matrix_2pn(lib, M: np.ndarray, p: int, n: int) -> Dict[str, object]:
    s2 = exact_padic_snf(lib, M, 2)
    sp = exact_padic_snf(lib, M, p)
    sn = exact_padic_snf(lib, M, n) if n != p else sp
    assert s2["rk_Q"] == sp["rk_Q"] == sn["rk_Q"], f"rk_Q mismatch: {s2['rk_Q']}, {sp['rk_Q']}, {sn['rk_Q']}"
    return {
        "shape": [int(M.shape[0]), int(M.shape[1])],
        "rk_Q": s2["rk_Q"],
        "rk_F2": s2["rk_Fq"], "tor_2": s2["tor_q"], "sum_v2": s2["sum_vq"], "v2_hist": s2["vq_hist"],
        "rk_Fp": sp["rk_Fq"], "tor_p": sp["tor_q"], "sum_vp": sp["sum_vq"], "vp_hist": sp["vq_hist"],
        "rk_Fn": sn["rk_Fq"], "tor_n": sn["tor_q"], "sum_vn": sn["sum_vq"],
    }


# =============================================================================
# 3. Matrix Constructors for 1D Signals on Z_p
# =============================================================================

def square_split_mat(vec: np.ndarray, X: int) -> np.ndarray:
    """M[u, v] = vec[u + X * v] for 0 <= u, v < X."""
    return vec[: X * X].reshape((X, X)).T.copy()


def additive_shift_mat(vec: np.ndarray) -> np.ndarray:
    """M[u, v] = vec[(u + v) % p] (p x p)."""
    p = len(vec)
    idx = (np.arange(p)[:, None] + np.arange(p)[None, :]) % p
    return vec[idx]


def difference_mat(vec: np.ndarray) -> np.ndarray:
    """D[x, c-1] = vec[(x + c) % p] - vec[x] for x in 0..p-1, c in 1..p-1."""
    p = len(vec)
    xs = np.arange(p)[:, None]
    cs = np.arange(1, p)[None, :]
    return vec[(xs + cs) % p] - vec[xs]


def diff_shift1_sq_mat(vec: np.ndarray, X: int) -> np.ndarray:
    """Square-split matrix of 1-step difference d(x) = vec[(x+1)%p] - vec[x]."""
    p = len(vec)
    d1 = np.roll(vec, -1) - vec
    return d1[: X * X].reshape((X, X)).T.copy()


# =============================================================================
# 4. Main Runner
# =============================================================================

def main() -> None:
    t0 = time.time()
    print("=" * 114)
    print("WAVE 32A / SKETCH 34 — EXP 4: DIRECT secp256k1 CROSSOVER (p-ADIC & 2-ADIC SNF TORSION VS. SMART n = p)")
    print("=" * 114, flush=True)

    lib = compile_snf_lib()
    rng = random.Random(20263204)
    primes = [43, 67, 79, 97]
    all_prime_results = []

    for p in primes:
        tp = time.time()
        n, G, pts, pt_to_k = enumerate_prime_curve(p, 0, 7)
        assert n != p and is_prime(n)
        a_an, c_an = find_matched_anomalous(p)
        n_an, G_an, pts_an, pt_to_k_an = enumerate_prime_curve(p, a_an, c_an)
        assert n_an == p
        phiG, phi_map = smart_hensel_lift_phi(p, a_an, c_an, G_an, pts_an)
        inv_phiG = mod_inv(phiG, p)
        X = int(math.isqrt(p))

        # Build exact signals (valid_01, lsb_01, scalar_k) for EVERY regime!
        # 1. Secp (y^2 = x^3 + 7, canonical y-even lift)
        secp_val = np.zeros(p, dtype=np.int64)
        secp_k = np.zeros(p, dtype=np.int64)
        secp_lsb = np.zeros(p, dtype=np.int64)
        for k, (x, y) in enumerate(pts, start=1):
            if y % 2 == 0:
                secp_val[x] = 1
                secp_k[x] = k
                secp_lsb[x] = k & 1

        # 2. Smart_RawXY (anomalous curve E_anom, raw x-coord, canonical y-even lift)
        raw_val = np.zeros(p, dtype=np.int64)
        raw_k = np.zeros(p, dtype=np.int64)
        raw_lsb = np.zeros(p, dtype=np.int64)
        # 3. Smart_Phi_Mask50 (Hensel phi-coord masked to y-even points)
        phi50_val = np.zeros(p, dtype=np.int64)
        phi50_k = np.zeros(p, dtype=np.int64)
        phi50_lsb = np.zeros(p, dtype=np.int64)
        for k, (x, y) in enumerate(pts_an, start=1):
            if y % 2 == 0:
                raw_val[x] = 1
                raw_k[x] = k
                raw_lsb[x] = k & 1
                u = phi_map[(x, y)]
                phi50_val[u] = 1
                phi50_k[u] = k
                phi50_lsb[u] = k & 1

        # 4. Smart_Phi_Full (Hensel phi-coord on ALL u in 0..p-1)
        phif_val = np.ones(p, dtype=np.int64); phif_val[0] = 0
        phif_k = np.array([(u * inv_phiG) % p for u in range(p)], dtype=np.int64)
        phif_lsb = (phif_k & 1).astype(np.int64)

        # 5. Smart_Phi_QuadMix_Full & Mask50 (quadratic-phase obfuscated Hensel coordinate!)
        quadf_k = np.array([((u * u + u + 1) * inv_phiG) % p for u in range(p)], dtype=np.int64)
        quadf_val = (quadf_k != 0).astype(np.int64)
        quadf_lsb = (quadf_k & 1).astype(np.int64)

        quad50_val = phi50_val.copy()
        quad50_k = np.where(phi50_val == 1, quadf_k, 0).astype(np.int64)
        quad50_lsb = (quad50_k & 1).astype(np.int64)

        # 6. Rand_Matched (random permutation/values in 1..n-1 on Secp's exact valid mask)
        rand_val = secp_val.copy()
        rand_k = np.zeros(p, dtype=np.int64)
        valid_xs = [x for x in range(p) if secp_val[x] == 1]
        r_ks = rng.sample(range(1, n), len(valid_xs))
        for x, kv in zip(valid_xs, r_ks):
            rand_k[x] = kv
        rand_lsb = (rand_k & 1).astype(np.int64)

        regimes = [
            ("Secp_y2_x3_7", secp_val, secp_lsb, secp_k),
            ("Smart_RawXY", raw_val, raw_lsb, raw_k),
            ("Smart_Phi_Full", phif_val, phif_lsb, phif_k),
            ("Smart_Phi_Mask50", phi50_val, phi50_lsb, phi50_k),
            ("Smart_QuadMix_Full", quadf_val, quadf_lsb, quadf_k),
            ("Smart_QuadMix_Mask50", quad50_val, quad50_lsb, quad50_k),
            ("Rand_Matched", rand_val, rand_lsb, rand_k),
        ]

        print(f"\n--- p = {p}, n(Secp) = {n}, E_anom: y^2=x^3+{a_an}x+{c_an} (n={p}, phi(G)={phiG}), sq={X}x{X} ---", flush=True)
        print(
            f"  {'Regime':<21} | {'k_sq (t2/tp/tn)':>15} | {'k_shf (t2/tp/tn)':>16} | "
            f"{'Dk_full (t2/tp/tn)':>18} | {'lsb_sq (t2/tp)':>14} | {'lsb_shf (t2/tp)':>15} | {'val_shf (t2/tp)':>15}",
            flush=True,
        )
        print("  " + "-" * 128, flush=True)

        p_rec: Dict[str, object] = {
            "p": p, "n": n, "G": list(G), "anom_a": a_an, "anom_c": c_an, "G_anom": list(G_an),
            "smart_phiG": phiG, "X_sq": X, "regimes": {},
        }

        for rname, v_val, v_lsb, v_k in regimes:
            mats = {
                "k_sq": square_split_mat(v_k, X),
                "k_shift": additive_shift_mat(v_k),
                "Dk_full": difference_mat(v_k),
                "Dk_shift1_sq": diff_shift1_sq_mat(v_k, X),
                "lsb_sq": square_split_mat(v_lsb, X),
                "lsb_shift": additive_shift_mat(v_lsb),
                "Dlsb_full": difference_mat(v_lsb),
                "val_sq": square_split_mat(v_val, X),
                "val_shift": additive_shift_mat(v_val),
            }
            r_out = {}
            for mname, M in mats.items():
                r_out[mname] = analyze_matrix_2pn(lib, M, p, n)
            p_rec["regimes"][rname] = r_out

            ksq = r_out["k_sq"]; ksh = r_out["k_shift"]; dkf = r_out["Dk_full"]
            lsq = r_out["lsb_sq"]; lsh = r_out["lsb_shift"]; vsh = r_out["val_shift"]
            s_ksq = f"{ksq['tor_2']}/{ksq['tor_p']}/{ksq['tor_n']}"
            s_ksh = f"{ksh['tor_2']}/{ksh['tor_p']}/{ksh['tor_n']}"
            s_dkf = f"{dkf['tor_2']}/{dkf['tor_p']}/{dkf['tor_n']}"
            s_lsq = f"{lsq['tor_2']}/{lsq['tor_p']}"
            s_lsh = f"{lsh['tor_2']}/{lsh['tor_p']}"
            s_vsh = f"{vsh['tor_2']}/{vsh['tor_p']}"
            print(
                f"  {rname:<21} | {s_ksq:>15} | {s_ksh:>16} | {s_dkf:>18} | "
                f"{s_lsq:>14} | {s_lsh:>15} | {s_vsh:>15}",
                flush=True,
            )

        # Auxiliary check (explicitly separated from x-only!): Full-curve group-law carry matrix
        # C_add[i, j] = k(P_i) + k(P_j) - k(P_i + P_j) in {0, n} on first m = min(20, n-1) points!
        # On Smart_RawXY (n = p), EVERY nonzero entry is p => rk_Fp = 0, tor_p = rk_Q!
        # On Secp (n != p), EVERY nonzero entry is n => tor_p = 0, tor_n = rk_Q!
        m_aux = min(20, n - 1, p - 1)
        def group_carry_mat(pts_list, pt_map, a_c, p_c, ord_c):
            M = np.zeros((m_aux, m_aux), dtype=np.int64)
            for i in range(m_aux):
                P = pts_list[i]; kP = i + 1
                for j in range(m_aux):
                    Q = pts_list[j]; kQ = j + 1
                    R = ec_add(P, Q, a_c, p_c)
                    kR = 0 if R is None else pt_map[R]
                    M[i, j] = kP + kQ - kR
            return M
        M_carry_secp = group_carry_mat(pts, pt_to_k, 0, p, n)
        M_carry_raw = group_carry_mat(pts_an, pt_to_k_an, a_an, p, p)
        aux_secp = analyze_matrix_2pn(lib, M_carry_secp, p, n)
        aux_raw = analyze_matrix_2pn(lib, M_carry_raw, p, p)
        p_rec["aux_group_carry_20x20"] = {"Secp": aux_secp, "Smart_RawXY": aux_raw}
        print(
            f"  [Aux GroupCarry {m_aux}x{m_aux}] Secp: rkQ={aux_secp['rk_Q']}, tor_p={aux_secp['tor_p']}, tor_n={aux_secp['tor_n']} | "
            f"Smart_RawXY: rkQ={aux_raw['rk_Q']}, tor_p={aux_raw['tor_p']} (elapsed {time.time()-tp:.2f}s)",
            flush=True,
        )
        all_prime_results.append(p_rec)

    payload = {
        "meta": {"experiment": "exp4_padic_secp_vs_smart", "elapsed_s": round(time.time() - t0, 2), "primes": primes},
        "ladder": all_prime_results,
    }
    out_path = "/content/exp4_results.json"
    if os.path.isdir("/content"):
        with open(out_path, "w") as f:
            json.dump(payload, f, separators=(",", ":"))
        print(f"\nSaved {out_path} ({os.path.getsize(out_path)} bytes)", flush=True)
    print(f"Total Exp 4 elapsed: {payload['meta']['elapsed_s']}s", flush=True)


if __name__ == "__main__":
    main()
