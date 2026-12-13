#!/usr/bin/env python3
"""
Wave 34B / Sketch 42 — Experiment 2:
The Circulant Limit M_{G,c,xi}^inf, Exact Curve Geometry of X_S = C_c x_E C_c^{(S)},
Exhaustive All-(c, S) & All-(xi, s) Weil Audits, k=3 Deligne Surface Preview,
and Direct Single-Fixed-Generator Weighted Matrix Audit (y^2=x^3+7, a=-3, Smart n=p).
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import subprocess
import tempfile
import time
from collections import defaultdict
from typing import Dict, List, Tuple

import numpy as np

from exp1_finite_L_schatten_and_resonance import (
    curve_order,
    ec_add,
    enumerate_prime_curve,
    find_matched_anomalous,
    find_prime_a_minus3,
    is_prime,
    mod_inv,
    smart_hensel_lift_phi,
)


# =============================================================================
# 0. Exact Symbolic Verification of Q4(x; xR) & Disc_x(Q4) over Z[a, b, c, xR]
# =============================================================================

def verify_universal_q4_and_disc() -> Dict:
    """Pure integer multivariate polynomial check over Z[x, xR, a, b, c]."""
    def mul_p(p1, p2):
        r = defaultdict(int)
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                r[tuple(u + v for u, v in zip(k1, k2))] += v1 * v2
        return {k: v for k, v in r.items() if v != 0}

    def add_p(p1, p2, sgn=1):
        r = defaultdict(int, p1)
        for k, v in p2.items():
            r[k] += sgn * v
        return {k: v for k, v in r.items() if v != 0}

    def K(v, dim):
        return {(0,) * dim: v} if v else {}

    def P(poly, e, dim):
        r = K(1, dim)
        for _ in range(e):
            r = mul_p(r, poly)
        return r

    # 5-var: (x, xR, a, b, c)
    X  = {(1, 0, 0, 0, 0): 1}
    XR = {(0, 1, 0, 0, 0): 1}
    A  = {(0, 0, 1, 0, 0): 1}
    B  = {(0, 0, 0, 1, 0): 1}
    C  = {(0, 0, 0, 0, 1): 1}

    F = add_p(
        add_p(mul_p(K(-1, 5), P(X, 3, 5)), mul_p(add_p(mul_p(K(3, 5), XR), C, -1), P(X, 2, 5))),
        add_p(
            mul_p(add_p(mul_p(K(2, 5), mul_p(C, XR)), A), X),
            add_p(add_p(mul_p(K(2, 5), B), mul_p(A, XR)), mul_p(C, P(XR, 2, 5)), -1),
        ),
    )
    fx = add_p(add_p(P(X, 3, 5), mul_p(A, X)), B)
    fR = add_p(add_p(P(XR, 3, 5), mul_p(A, XR)), B)
    P6 = add_p(mul_p(F, F), mul_p(K(4, 5), mul_p(fR, fx)), -1)

    # Claimed Q4(x; xR)
    c4 = K(1, 5)
    c3 = add_p(mul_p(K(-4, 5), XR), mul_p(K(2, 5), C))
    c2 = add_p(add_p(mul_p(K(-6, 5), mul_p(XR, C)), mul_p(K(-2, 5), A)), P(C, 2, 5))
    c1 = add_p(
        add_p(mul_p(K(-4, 5), mul_p(XR, A)), mul_p(K(-2, 5), mul_p(XR, P(C, 2, 5)))),
        add_p(mul_p(K(-2, 5), mul_p(A, C)), mul_p(K(-8, 5), B)),
    )
    c0 = add_p(
        add_p(mul_p(P(XR, 2, 5), P(C, 2, 5)), mul_p(K(-2, 5), mul_p(XR, mul_p(A, C)))),
        add_p(mul_p(K(-4, 5), mul_p(XR, B)), add_p(P(A, 2, 5), mul_p(K(-4, 5), mul_p(B, C)))),
    )
    Q4 = add_p(
        add_p(mul_p(c4, P(X, 4, 5)), mul_p(c3, P(X, 3, 5))),
        add_p(add_p(mul_p(c2, P(X, 2, 5)), mul_p(c1, X)), c0),
    )
    sq_diff = P(add_p(X, XR, -1), 2, 5)
    assert add_p(P6, mul_p(sq_diff, Q4), -1) == {}, "P6 != (x - xR)^2 * Q4!"

    # Now 4-var discriminant in (xR, a, b, c)
    def drop_x(poly):
        return {k[1:]: v for k, v in poly.items()}

    b1, c1_, d1, e1 = drop_x(c3), drop_x(c2), drop_x(c1), drop_x(c0)
    terms = [
        (256, P(e1, 3, 4)), (-192, mul_p(b1, mul_p(d1, P(e1, 2, 4)))),
        (-128, mul_p(P(c1_, 2, 4), P(e1, 2, 4))), (144, mul_p(c1_, mul_p(P(d1, 2, 4), e1))),
        (-27, P(d1, 4, 4)), (144, mul_p(P(b1, 2, 4), mul_p(c1_, P(e1, 2, 4)))),
        (-6, mul_p(P(b1, 2, 4), mul_p(P(d1, 2, 4), e1))), (-80, mul_p(b1, mul_p(P(c1_, 2, 4), mul_p(d1, e1)))),
        (18, mul_p(b1, mul_p(c1_, P(d1, 3, 4)))), (16, mul_p(P(c1_, 4, 4), e1)),
        (-4, mul_p(P(c1_, 3, 4), P(d1, 2, 4))), (-27, mul_p(P(b1, 4, 4), P(e1, 2, 4))),
        (18, mul_p(P(b1, 3, 4), mul_p(c1_, mul_p(d1, e1)))), (-4, mul_p(P(b1, 3, 4), P(d1, 3, 4))),
        (-4, mul_p(P(b1, 2, 4), mul_p(P(c1_, 3, 4), e1))), (1, mul_p(P(b1, 2, 4), mul_p(P(c1_, 2, 4), P(d1, 2, 4)))),
    ]
    disc = {}
    for coef, poly in terms:
        disc = add_p(disc, mul_p(K(coef, 4), poly))

    XR4 = {(1, 0, 0, 0): 1}; A4 = {(0, 1, 0, 0): 1}; B4 = {(0, 0, 1, 0): 1}; C4 = {(0, 0, 0, 1): 1}
    fR4 = add_p(add_p(P(XR4, 3, 4), mul_p(A4, XR4)), B4)
    Q2 = add_p(
        mul_p(K(27, 4), P(add_p(mul_p(P(C4, 2, 4), XR4), mul_p(K(4, 4), B4), -1), 2, 4)),
        P(add_p(P(C4, 2, 4), mul_p(K(4, 4), A4)), 3, 4),
    )
    claimed_disc = mul_p(K(-256, 4), mul_p(P(fR4, 2, 4), Q2))
    assert add_p(disc, claimed_disc, -1) == {}, "Disc_x(Q4) factorization mismatch!"

    return {
        "q4_factorization_exact_over_Z": True,
        "disc_factorization_exact_over_Z": True,
        "disc_formula": "-256 * (xR^3 + a*xR + b)^2 * (27*(c^2*xR - 4*b)^2 + (c^2 + 4*a)^3)",
        "branch_locus_size_cap": 5,
        "genus_Cc_cap": 4,
        "genus_XS_cap": 25,
    }


# =============================================================================
# 1. OpenMP C Accelerator for Exhaustive All-(c, S) X_S Curve Audits
# =============================================================================

C_SRC = r"""
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

/* Exact exhaustive scan of all c in [1, max_c] and all s in [1, n-1] for:
   - unsigned #X_S(F_p) = (cnt_un * cnt_un)(s) vs N^2 / n
   - y_even signed convolution (cnt_ev * cnt_ev)(s)
   - QR signed convolution (cnt_qr * cnt_qr)(s)
   - exact tr4*n for each c!
   O(max_c * n^2) parallelized across c with OpenMP (instant on 32 cores!). */
void scan_all_c_S_exact(
    const int *x_of_k, const int *x_to_k0, const int *x_to_k1,
    const int *s_ev, const int *s_qr,
    int p, int n, int max_c, int do_qr,
    double *out_max_un_dev, int *out_worst_un_c, int *out_worst_un_s,
    int *out_max_ev, int *out_worst_ev_c, int *out_worst_ev_s,
    int *out_max_qr, int *out_worst_qr_c, int *out_worst_qr_s,
    double *out_max_tr4n_un, double *out_max_tr4n_ev, double *out_max_tr4n_qr
) {
    double g_max_un = 0.0, g_max_tr4_un = 0.0, g_max_tr4_ev = 0.0, g_max_tr4_qr = 0.0;
    int g_w_un_c = 0, g_w_un_s = 0;
    int g_max_ev = 0, g_w_ev_c = 0, g_w_ev_s = 0;
    int g_max_qr = 0, g_w_qr_c = 0, g_w_qr_s = 0;

    #pragma omp parallel
    {
        int *cnt_un = (int *)malloc((size_t)n * sizeof(int));
        int *cnt_ev = (int *)malloc((size_t)n * sizeof(int));
        int *cnt_qr = (int *)malloc((size_t)n * sizeof(int));
        double l_max_un = 0.0, l_tr4_un = 0.0, l_tr4_ev = 0.0, l_tr4_qr = 0.0;
        int l_w_un_c = 0, l_w_un_s = 0;
        int l_max_ev = 0, l_w_ev_c = 0, l_w_ev_s = 0;
        int l_max_qr = 0, l_w_qr_c = 0, l_w_qr_s = 0;

        #pragma omp for schedule(dynamic, 2)
        for (int c = 1; c <= max_c; ++c) {
            memset(cnt_un, 0, (size_t)n * sizeof(int));
            memset(cnt_ev, 0, (size_t)n * sizeof(int));
            if (do_qr) memset(cnt_qr, 0, (size_t)n * sizeof(int));
            long long N = 0;
            for (int k1 = 1; k1 < n; ++k1) {
                int x2 = x_of_k[k1] + c;
                if (x2 >= p) x2 -= p;
                int k2a = x_to_k0[x2];
                if (k2a > 0) {
                    int d = k2a - k1; if (d < 0) d += n;
                    cnt_un[d]++;
                    cnt_ev[d] += s_ev[k1] * s_ev[k2a];
                    if (do_qr) cnt_qr[d] += s_qr[k1] * s_qr[k2a];
                    N++;
                }
                int k2b = x_to_k1[x2];
                if (k2b > 0) {
                    int d = k2b - k1; if (d < 0) d += n;
                    cnt_un[d]++;
                    cnt_ev[d] += s_ev[k1] * s_ev[k2b];
                    if (do_qr) cnt_qr[d] += s_qr[k1] * s_qr[k2b];
                    N++;
                }
            }
            double mean_un = ((double)N * (double)N) / (double)n;
            double sum_sq_un = 0.0, sum_sq_ev = 0.0, sum_sq_qr = 0.0;

            for (int s = 0; s < n; ++s) {
                long long cu = 0, ce = 0, cq = 0;
                for (int d = 0; d < n; ++d) {
                    int d2 = s - d;
                    if (d2 < 0) d2 += n;
                    cu += (long long)cnt_un[d] * cnt_un[d2];
                    ce += (long long)cnt_ev[d] * cnt_ev[d2];
                    if (do_qr) cq += (long long)cnt_qr[d] * cnt_qr[d2];
                }
                double du = fabs((double)cu - mean_un);
                sum_sq_un += du * du;
                sum_sq_ev += (double)ce * (double)ce;
                if (do_qr) sum_sq_qr += (double)cq * (double)cq;
                if (s > 0) {
                    if (du > l_max_un) { l_max_un = du; l_w_un_c = c; l_w_un_s = s; }
                    int ae = (ce < 0) ? (int)(-ce) : (int)ce;
                    if (ae > l_max_ev) { l_max_ev = ae; l_w_ev_c = c; l_w_ev_s = s; }
                    if (do_qr) {
                        int aq = (cq < 0) ? (int)(-cq) : (int)cq;
                        if (aq > l_max_qr) { l_max_qr = aq; l_w_qr_c = c; l_w_qr_s = s; }
                    }
                }
            }
            /* Parseval: sum |lam|^4 * n = n^2 * sum_s |(m*m)(s)|^2 = sum_s (n^2 (m*m)(s))^2 / n^2! */
            double inv_n2 = 1.0 / ((double)n * (double)n);
            double t_un = sum_sq_un * inv_n2;
            double t_ev = sum_sq_ev * inv_n2;
            double t_qr = sum_sq_qr * inv_n2;
            if (t_un > l_tr4_un) l_tr4_un = t_un;
            if (t_ev > l_tr4_ev) l_tr4_ev = t_ev;
            if (do_qr && t_qr > l_tr4_qr) l_tr4_qr = t_qr;
        }
        free(cnt_un); free(cnt_ev); free(cnt_qr);
        #pragma omp critical
        {
            if (l_max_un > g_max_un) { g_max_un = l_max_un; g_w_un_c = l_w_un_c; g_w_un_s = l_w_un_s; }
            if (l_max_ev > g_max_ev) { g_max_ev = l_max_ev; g_w_ev_c = l_w_ev_c; g_w_ev_s = l_w_ev_s; }
            if (l_max_qr > g_max_qr) { g_max_qr = l_max_qr; g_w_qr_c = l_w_qr_c; g_w_qr_s = l_w_qr_s; }
            if (l_tr4_un > g_max_tr4_un) g_max_tr4_un = l_tr4_un;
            if (l_tr4_ev > g_max_tr4_ev) g_max_tr4_ev = l_tr4_ev;
            if (l_tr4_qr > g_max_tr4_qr) g_max_tr4_qr = l_tr4_qr;
        }
    }
    *out_max_un_dev = g_max_un; *out_worst_un_c = g_w_un_c; *out_worst_un_s = g_w_un_s;
    *out_max_ev = g_max_ev; *out_worst_ev_c = g_w_ev_c; *out_worst_ev_s = g_w_ev_s;
    *out_max_qr = g_max_qr; *out_worst_qr_c = g_w_qr_c; *out_worst_qr_s = g_w_qr_s;
    *out_max_tr4n_un = g_max_tr4_un; *out_max_tr4n_ev = g_max_tr4_ev; *out_max_tr4n_qr = g_max_tr4_qr;
}
"""


def compile_c():
    tmp = tempfile.mkdtemp(prefix="fixedg_c_")
    c_path = os.path.join(tmp, "xs_scan.c")
    so_path = os.path.join(tmp, "xs_scan.so")
    with open(c_path, "w") as f:
        f.write(C_SRC)
    subprocess.check_call(["gcc", "-O3", "-fopenmp", "-shared", "-fPIC", c_path, "-o", so_path, "-lm"])
    lib = ctypes.CDLL(so_path)
    ip = ctypes.POINTER(ctypes.c_int)
    dp = ctypes.POINTER(ctypes.c_double)
    lib.scan_all_c_S_exact.argtypes = [
        ip, ip, ip, ip, ip,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        dp, ip, ip, ip, ip, ip, ip, ip, ip, dp, dp, dp,
    ]
    return lib


# =============================================================================
# 2. Helper: Build Discrete Ramp w_L(y) & Evaluate Fixed-G Weighted Matrices
# =============================================================================

def ramp_weights_mod_p(p: int, L: int) -> Tuple[np.ndarray, np.ndarray]:
    """Exact symmetric discrete ramp r_L(y) = min(y, p-y, L)/L and odd w_L(y) = r_L(y) * (-1)^y."""
    assert L >= 2 and L % 2 == 0 and L < p
    r = np.array([min(y, p - y, L) / float(L) for y in range(p)], dtype=np.float64)
    w = np.zeros(p, dtype=np.float64)
    for y in range(1, p):
        w[y] = r[y] * (-1.0 if (y % 2 == 1) else 1.0)
    return r, w


def audit_curve_all_xi_and_k3(p: int, n: int, pts, c: int = 1, xi_list=None) -> Dict:
    """
    For fixed shift c:
      1. Exact check of trigonometric identities (err < 1e-13)
      2. Scan all xi in xi_list for unsigned, y_even, RAMP y_even, and QR(y/p)
      3. Compute k=3 (Schatten-6 surface X_S^{(3)}) preview at xi=0!
    """
    x_to_pts = defaultdict(list)
    x_to_kev = {}
    x_to_kqr = {}
    L_ramp = max(2, 2 * (p // 20))
    r_ramp, w_ramp = ramp_weights_mod_p(p, L_ramp)
    for k, (x, y) in enumerate(pts, start=1):
        se = 1.0 if (y % 2 == 0) else -1.0
        sq = 1.0 if pow(y, (p - 1) // 2, p) == 1 else -1.0
        sr = w_ramp[y]
        x_to_pts[x].append((k, y, se, sq, sr))
        if se > 0:
            x_to_kev[x] = (k, y)
        if sq > 0:
            x_to_kqr[x] = (k, y)

    edges = []
    for k1, (x1, y1) in enumerate(pts, start=1):
        se1 = 1.0 if (y1 % 2 == 0) else -1.0
        sq1 = 1.0 if pow(y1, (p - 1) // 2, p) == 1 else -1.0
        sr1 = w_ramp[y1]
        for k2, _y2, se2, sq2, sr2 in x_to_pts.get((x1 + c) % p, []):
            edges.append((x1, (k2 - k1) % n, se1 * se2, sq1 * sq2, sr1 * sr2))

    # 1. Verify exact trigonometric identity at alpha_* = (n-1)//2, xi = 1
    alpha_star = (n - 1) // 2
    xi_chk = 1
    m_ev_chk = np.zeros(n, dtype=np.complex128)
    m_un_chk = np.zeros(n, dtype=np.complex128)
    m_rp_chk = np.zeros(n, dtype=np.complex128)
    for x1, d, ve, _vq, vr in edges:
        ph = np.exp(2j * math.pi * xi_chk * x1 / p)
        m_ev_chk[d] += ph * ve / n
        m_un_chk[d] += ph / n
        m_rp_chk[d] += ph * vr / n
    lam_ev = np.fft.fft(m_ev_chk)[alpha_star]
    lam_un = np.fft.fft(m_un_chk)[alpha_star]
    lam_rp = np.fft.fft(m_rp_chk)[alpha_star]
    dir_ev = (4.0 / n) * sum(
        np.exp(2j * math.pi * xi_chk * x / p)
        * math.sin(2 * math.pi * alpha_star * x_to_kev[x][0] / n)
        * math.sin(2 * math.pi * alpha_star * x_to_kev[(x + c) % p][0] / n)
        for x in range(p) if x in x_to_kev and (x + c) % p in x_to_kev
    )
    dir_un = (4.0 / n) * sum(
        np.exp(2j * math.pi * xi_chk * x / p)
        * math.cos(2 * math.pi * alpha_star * x_to_kev[x][0] / n)
        * math.cos(2 * math.pi * alpha_star * x_to_kev[(x + c) % p][0] / n)
        for x in range(p) if x in x_to_kev and (x + c) % p in x_to_kev
    )
    dir_rp = (4.0 / n) * sum(
        np.exp(2j * math.pi * xi_chk * x / p)
        * r_ramp[x_to_kev[x][1]] * r_ramp[x_to_kev[(x + c) % p][1]]
        * math.sin(2 * math.pi * alpha_star * x_to_kev[x][0] / n)
        * math.sin(2 * math.pi * alpha_star * x_to_kev[(x + c) % p][0] / n)
        for x in range(p) if x in x_to_kev and (x + c) % p in x_to_kev
    )
    id_err = max(abs(lam_ev - dir_ev), abs(lam_un - dir_un), abs(lam_rp - dir_rp))
    assert id_err < 1e-11, f"Trig identity mismatch: {id_err}"

    # 2. Scan xi in xi_list
    if xi_list is None:
        xi_list = list(range(p))
    modes = [("unsigned", None), ("y_even", 2), ("ramp_y_even", 4)]
    if p % 4 == 3:
        modes.append(("qr", 3))

    xi_stats = {}
    for mname, idx in modes:
        max_conv_snz = 0.0
        max_tr4_n = 0.0
        max_eig = 0.0
        # k = 3 surface preview at xi = 0
        k3_max_over_p = 0.0
        k3_tr6_n2 = 0.0
        for xi in xi_list:
            mc = np.zeros(n, dtype=np.complex128)
            for tup in edges:
                x1, d = tup[0], tup[1]
                w = 1.0 if idx is None else tup[idx]
                mc[d] += w * np.exp(2j * math.pi * xi * x1 / p) / n
            if mname == "unsigned" and xi == 0:
                mc = mc - np.mean(mc)
            fmc = np.fft.fft(mc)
            conv2 = np.fft.ifft(fmc * fmc) * (n * n)
            tr4 = float(np.sum(np.abs(fmc) ** 4))
            m_snz = float(np.max(np.abs(conv2[1:])))
            if m_snz > max_conv_snz:
                max_conv_snz = m_snz
            if tr4 * n > max_tr4_n:
                max_tr4_n = tr4 * n
            me = float(np.max(np.abs(fmc[1:]))) if (mname == "unsigned" and xi == 0) else float(np.max(np.abs(fmc)))
            if me > max_eig:
                max_eig = me
            if xi == 0:
                conv3 = np.fft.ifft(fmc ** 3) * (n ** 3)
                k3_max_over_p = float(np.max(np.abs(conv3[1:]))) / p
                k3_tr6_n2 = float(np.sum(np.abs(fmc) ** 6)) * (n ** 2)
        xi_stats[mname] = {
            "max_conv_snz_over_sqrtp": round(max_conv_snz / math.sqrt(p), 4),
            "max_tr4_times_n": round(max_tr4_n, 4),
            "max_eig_all_alpha_xi": round(max_eig, 5),
            "k3_surface_max_over_p": round(k3_max_over_p, 4),
            "k3_tr6_times_n2": round(k3_tr6_n2, 4),
        }

    return {
        "p": p, "n": n, "c": c, "num_xi_scanned": len(xi_list),
        "L_ramp": L_ramp, "trig_identity_max_err": float(f"{id_err:.2e}"),
        "modes": xi_stats,
    }


def fixed_g_weighted_matrix_audit(p: int, n: int, pts) -> Dict:
    """
    Directly construct the SINGLE-FIXED-GENERATOR weighted matrices W on square (X, X)
    and unbalanced (X_u, Y_u) splits for:
      - x-only cos: w(x) = (-1)^k * cos(pi*k/n) = cos(2pi*((n-1)/2)*k/n)  [sign == lsb(min(k, n-k))!]
      - y_even sin: w(x) = (-1)^k * sin(pi*k/n) = -sin(2pi*((n-1)/2)*k/n) [sign == lsb(k_ev)!]
      - ramp y_even sin: w(x) = r_L(y_ev) * (-1)^k * sin(pi*k/n)          [sign == lsb(k_ev)!]
      - QR sin (if p=3 mod 4): w(x) = (-1)^k_qr * sin(pi*k_qr/n)          [sign == lsb(k_qr)!]
    Verify 100% exact sign agreement on valid keys and measure R_FKLMS & Gram off-diag!
    """
    L_ramp = max(2, 2 * (p // 20))
    r_ramp, _ = ramp_weights_mod_p(p, L_ramp)
    w_cos = np.zeros(p, dtype=np.float64)
    w_ev = np.zeros(p, dtype=np.float64)
    w_rp = np.zeros(p, dtype=np.float64)
    w_qr = np.zeros(p, dtype=np.float64)
    alpha_star = (n - 1) // 2

    for k, (x, y) in enumerate(pts, start=1):
        if y % 2 == 0:
            # Verify exact trigonometric sign identities!
            val_cos = math.cos(2.0 * math.pi * alpha_star * k / n)
            kmin = min(k, n - k)
            sgn_kmin = -1.0 if (kmin % 2 == 1) else 1.0
            assert val_cos * sgn_kmin > 0, f"cos sign mismatch at k={k}"
            w_cos[x] = val_cos

            val_sin = -math.sin(2.0 * math.pi * alpha_star * k / n)
            sgn_k = -1.0 if (k % 2 == 1) else 1.0
            assert val_sin * sgn_k > 0, f"sin sign mismatch at k={k}"
            w_ev[x] = val_sin
            w_rp[x] = r_ramp[y] * val_sin
        if p % 4 == 3 and pow(y, (p - 1) // 2, p) == 1:
            val_qr = -math.sin(2.0 * math.pi * alpha_star * k / n)
            sgn_k = -1.0 if (k % 2 == 1) else 1.0
            assert val_qr * sgn_k > 0
            w_qr[x] = val_qr

    X_sq = int(math.isqrt(p))
    Y_sq = X_sq
    out = {"X_sq": X_sq, "Y_sq": Y_sq, "models": {}}
    vecs = [("xonly_cos", w_cos), ("y_even_sin", w_ev), ("ramp_y_even_sin", w_rp)]
    if p % 4 == 3:
        vecs.append(("qr_sin", w_qr))
    for name, vec in vecs:
        M = vec[: X_sq * Y_sq].reshape((Y_sq, X_sq)).T
        op = float(np.linalg.svd(M, compute_uv=False)[0])
        mass = float(np.sum(np.abs(M)))
        r_fklms = mass / (op * math.sqrt(X_sq * Y_sq)) if op > 0 else 0.0
        G = M.T @ M
        np.fill_diagonal(G, 0.0)
        max_off = float(np.max(np.abs(G))) if Y_sq > 1 else 0.0
        out["models"][name] = {
            "mass": round(mass, 3),
            "opNorm": round(op, 4),
            "R_FKLMS": round(r_fklms, 4),
            "max_gram_off": round(max_off, 4),
        }
    return out


def main():
    t0 = time.time()
    print("=" * 80)
    print("WAVE 34B EXP 2 — Circulant Limit Weil Curve X_S & Fixed-G Audit")
    print("=" * 80, flush=True)

    # 1. Exact universal symbolic identity check over Z[a, b, c, xR]
    q4_cert = verify_universal_q4_and_disc()
    print(f"  [SYMBOLIC Z[a,b,c,xR]] Q4 & Disc_x(Q4) identities 100% VERIFIED: {q4_cert['disc_formula']}", flush=True)

    lib = compile_c()
    clean_primes = [43, 67, 79, 97, 211, 349, 577, 991]

    all_cS_records = []
    xi_k3_records = []
    fixed_g_mat_records = []
    special_shift_records = []
    exact_curve_witnesses = []

    for p in clean_primes:
        n, G, pts = enumerate_prime_curve(p, 0, 7)
        b_m3, n_m3 = find_prime_a_minus3(p)
        _, G_m3, pts_m3 = enumerate_prime_curve(p, (-3) % p, b_m3)
        a_an, c_an = find_matched_anomalous(p)
        _, G_an, pts_an = enumerate_prime_curve(p, a_an, c_an)
        phiG, _ = smart_hensel_lift_phi(p, a_an, c_an, G_an, pts_an)

        # OpenMP C exhaustive all-(c, S) scan (ALL c in 1..p-1 for p <= 349, c in 1..30 for 577, 991)
        max_c = (p - 1) if p <= 349 else 30
        for fam, a_cur, b_cur, n_cur, pts_cur in [
            ("y2=x3+7", 0, 7, n, pts),
            ("a=-3", -3, b_m3, n_m3, pts_m3),
        ]:
            x_of_k = [0] * n_cur
            x_to_k0 = [0] * p
            x_to_k1 = [0] * p
            s_ev = [0] * n_cur
            s_qr = [0] * n_cur
            for k, (x, y) in enumerate(pts_cur, start=1):
                x_of_k[k] = x
                if x_to_k0[x] == 0:
                    x_to_k0[x] = k
                else:
                    x_to_k1[x] = k
                s_ev[k] = 1 if (y % 2 == 0) else -1
                s_qr[k] = 1 if pow(y, (p - 1) // 2, p) == 1 else -1

            c_mun = ctypes.c_double(0.0)
            c_wunc, c_wuns = ctypes.c_int(0), ctypes.c_int(0)
            c_mev, c_wevc, c_wevs = ctypes.c_int(0), ctypes.c_int(0), ctypes.c_int(0)
            c_mqr, c_wqrc, c_wqrs = ctypes.c_int(0), ctypes.c_int(0), ctypes.c_int(0)
            c_t4un, c_t4ev, c_t4qr = ctypes.c_double(0.0), ctypes.c_double(0.0), ctypes.c_double(0.0)
            do_qr = 1 if (p % 4 == 3) else 0
            lib.scan_all_c_S_exact(
                (ctypes.c_int * n_cur)(*x_of_k),
                (ctypes.c_int * p)(*x_to_k0),
                (ctypes.c_int * p)(*x_to_k1),
                (ctypes.c_int * n_cur)(*s_ev),
                (ctypes.c_int * n_cur)(*s_qr),
                p, n_cur, max_c, do_qr,
                ctypes.byref(c_mun), ctypes.byref(c_wunc), ctypes.byref(c_wuns),
                ctypes.byref(c_mev), ctypes.byref(c_wevc), ctypes.byref(c_wevs),
                ctypes.byref(c_mqr), ctypes.byref(c_wqrc), ctypes.byref(c_wqrs),
                ctypes.byref(c_t4un), ctypes.byref(c_t4ev), ctypes.byref(c_t4qr),
            )
            rec = {
                "p": p, "n": n_cur, "family": fam, "a": a_cur, "b": b_cur,
                "c_scanned": max_c, "total_XS_curves_scanned": max_c * (n_cur - 1),
                "un_max_dev_over_sqrtp": round(c_mun.value / math.sqrt(p), 4),
                "un_worst_c_s": [int(c_wunc.value), int(c_wuns.value)],
                "ev_max_over_sqrtp": round(c_mev.value / math.sqrt(p), 4),
                "ev_worst_c_s": [int(c_wevc.value), int(c_wevs.value)],
                "max_tr4n_un": round(c_t4un.value, 4),
                "max_tr4n_ev": round(c_t4ev.value, 4),
            }
            if do_qr:
                rec["qr_max_over_sqrtp"] = round(c_mqr.value / math.sqrt(p), 4)
                rec["qr_worst_c_s"] = [int(c_wqrc.value), int(c_wqrs.value)]
                rec["max_tr4n_qr"] = round(c_t4qr.value, 4)
            all_cS_records.append(rec)

        # Print summary for y2=x3+7 and a=-3
        r_s = all_cS_records[-2]
        r_m = all_cS_records[-1]
        print(
            f"  [ALL (c,S) p={p:3d}] y^2=x^3+7 ({r_s['total_XS_curves_scanned']:6d} curves): "
            f"un/√p={r_s['un_max_dev_over_sqrtp']:4.2f}, ev/√p={r_s['ev_max_over_sqrtp']:4.2f}"
            + (f", qr/√p={r_s['qr_max_over_sqrtp']:4.2f}" if p % 4 == 3 else "           ")
            + f" | a=-3: un/√p={r_m['un_max_dev_over_sqrtp']:4.2f}, ev/√p={r_m['ev_max_over_sqrtp']:4.2f}",
            flush=True,
        )

        # All-xi & k=3 surface preview at c=1
        xi_list = list(range(p)) if p <= 211 else ([0, 1, 2, 3, 5, 7, 11, 17, 29, 53] + list(range(p // 10, p, max(1, p // 25))))
        xi_list = sorted(set(x % p for x in xi_list))
        xk_secp = audit_curve_all_xi_and_k3(p, n, pts, c=1, xi_list=xi_list)
        xk_m3 = audit_curve_all_xi_and_k3(p, n_m3, pts_m3, c=1, xi_list=xi_list[:min(40, len(xi_list))])
        # Smart_Phi contrast: exact delta spike at Delta_0 -> tr4*n = p * (1 - 2/p)^4 * p ~ p^2!
        sp_lam = (p - 2) / p
        xi_k3_records.append({
            "p": p, "secp": xk_secp, "p521_m3": xk_m3,
            "smart_phi_exact": {
                "max_eig": round(sp_lam, 6),
                "tr4_times_n": round((p ** 2) * (sp_lam ** 4), 2),
                "k3_tr6_times_n2": round((p ** 3) * (sp_lam ** 6), 2),
                "conv2_spike_at_2Delta0": (p - 2) ** 2,
            },
        })

        # Special shift c^2 + 4a == 0 mod p (i.e. c^2 == 12 mod p on a = -3)
        if pow(12, (p - 1) // 2, p) == 1:
            c_spec = [c for c in range(1, p) if (c * c) % p == 12][0]
            xk_spec = audit_curve_all_xi_and_k3(p, n_m3, pts_m3, c=c_spec, xi_list=[0, 1, 2])
            special_shift_records.append({"p": p, "n": n_m3, "b": b_m3, "c_spec": c_spec, "audit": xk_spec})

        # Direct fixed-G weighted matrix audit
        fg_secp = fixed_g_weighted_matrix_audit(p, n, pts)
        fg_m3 = fixed_g_weighted_matrix_audit(p, n_m3, pts_m3)
        # Smart_Phi weighted matrix audit (in phi-coordinate, all generators collapse!)
        inv_phiG = mod_inv(phiG, p)
        alpha_sp = (p - 1) // 2
        w_sp = np.zeros(p, dtype=np.float64)
        for u in range(1, p):
            k_sp = (u * inv_phiG) % p
            w_sp[u] = -math.sin(2.0 * math.pi * alpha_sp * k_sp / p)
        X_sq = int(math.isqrt(p))
        M_sp = w_sp[: X_sq * X_sq].reshape((X_sq, X_sq)).T
        op_sp = float(np.linalg.svd(M_sp, compute_uv=False)[0])
        r_sp = float(np.sum(np.abs(M_sp))) / (op_sp * X_sq)
        fixed_g_mat_records.append({
            "p": p, "n": n, "n_m3": n_m3,
            "secp": fg_secp, "p521_m3": fg_m3,
            "smart_phi_sin": {"opNorm": round(op_sp, 4), "R_FKLMS": round(r_sp, 4)},
        })

        # Exact integer curve witnesses for pure-stdlib verifier (p = 43, 67, 79, 97)
        if p in (43, 67, 79, 97):
            x_to_pts = defaultdict(list)
            for k, (x, y) in enumerate(pts, start=1):
                se = 1 if (y % 2 == 0) else -1
                sq = 1 if pow(y, (p - 1) // 2, p) == 1 else -1
                x_to_pts[x].append((k, se, sq))
            cnt_un = [0] * n
            cnt_ev = [0] * n
            cnt_qr = [0] * n
            for k1, (x1, y1) in enumerate(pts, start=1):
                se1 = 1 if (y1 % 2 == 0) else -1
                sq1 = 1 if pow(y1, (p - 1) // 2, p) == 1 else -1
                for k2, se2, sq2 in x_to_pts.get((x1 + 1) % p, []):
                    d = (k2 - k1) % n
                    cnt_un[d] += 1
                    cnt_ev[d] += se1 * se2
                    if p % 4 == 3:
                        cnt_qr[d] += sq1 * sq2
            # Exact integer convolutions (cnt * cnt)(s)
            def exact_conv(arr):
                m = len(arr)
                return [sum(arr[d] * arr[(s - d) % m] for d in range(m)) for s in range(m)]

            cu = exact_conv(cnt_un)
            ce = exact_conv(cnt_ev)
            cq = exact_conv(cnt_qr) if p % 4 == 3 else None
            exact_curve_witnesses.append({
                "p": p, "n": n, "a": 0, "b": 7, "c": 1, "G": list(G),
                "N_edges": sum(cnt_un),
                "X0_un": cu[0], "X_snz_min_un": min(cu[1:]), "X_snz_max_un": max(cu[1:]),
                "sum_sq_ev_conv": sum(v * v for v in ce),
                "max_abs_ev_snz": max(abs(v) for v in ce[1:]),
                "sum_sq_qr_conv": sum(v * v for v in cq) if cq is not None else None,
                "max_abs_qr_snz": max(abs(v) for v in cq[1:]) if cq is not None else None,
            })

    out = {
        "meta": {"experiment": "exp2_circulant_weil_curve_and_fixed_g", "elapsed_s": round(time.time() - t0, 2)},
        "symbolic_q4_disc_cert": q4_cert,
        "exhaustive_all_cS_scan": all_cS_records,
        "all_xi_and_k3_surface_preview": xi_k3_records,
        "special_c2_plus_4a_zero": special_shift_records,
        "fixed_g_weighted_matrices": fixed_g_mat_records,
        "exact_witnesses": exact_curve_witnesses,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp2_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, separators=(",", ":"))
    print(f"\nExp 2 complete in {out['meta']['elapsed_s']}s -> {out_path} ({os.path.getsize(out_path)/1024:.1f} KB)")


if __name__ == "__main__":
    main()
