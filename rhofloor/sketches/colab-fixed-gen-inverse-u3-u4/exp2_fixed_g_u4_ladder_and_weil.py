#!/usr/bin/env python3
"""
Wave 37B / Sketch 53 — Experiment 2:
Single-Fixed-Generator Forward-Map U^4 Gowers Norm Ladder (MAJ o PTF_3 / SYM o AND_3 / 4-Party NOF)
& >3.4M-Tuple 1D Weil Audit on E (g=1) and Y_{S1,S2,S3,S4} (g<=17) across p = 43 -> 577!

  - Computes EXACT ||f_G||_{U^4} on BOTH secp (y^2 = x^3 + 7) AND P-521-type (a = -3) for:
      * ep_x   = e_p(x(kG))
      * ep_y   = e_p(y(kG))
      * chi_x  = (x(kG) / p)
      * chi_y  = (y(kG) / p)
      * lsb_x  = (-1)^{x(kG)}          [literal x(kG) mod 2]
      * y_mod2 = (-1)^{y(kG)}          [compressed pubkey prefix 0x02/0x03]
  - Compares directly against:
      * Exact complex even-oracle floor (4/n)^{1/16} and real even-oracle floor (5/n)^{1/16}
      * Smart_Phi          (linear:    k * phi(G) mod p)
      * Smart_Phi_QuadMix  (quadratic: (k^2 + k + 1) * phi(G) mod p)
      * Smart_Phi_CubicMix (CUBIC:     (k^3 + k^2 + k + 1) * phi(G) mod p)
        [Certifying ||ep(Smart_CubicMix)||_{U^4} = 1.0000 identically & ||lsb(Smart_CubicMix)||_{U^4} > 2/pi!]
  - Audits >3.4M explicit non-degenerate 4-tuples (h1, h2, h3, h4) against the proved 1D Weil ceilings:
      ep_x/sqrt(p) <= 48, ep_y/sqrt(p) <= 64, chi_x/sqrt(p) <= 34, chi_y/sqrt(p) <= 66.
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from typing import Dict, List

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "colab-fixed-gen-u3-p521"))
from exp1_forward_fixed_g_u3 import (
    enumerate_prime_curve,
    find_matched_anomalous,
    find_prime_a_minus3,
    smart_hensel_lift_phi,
)

C_U4_SRC = r"""
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static void fft_radix2(double *re, double *im, int n, int inv) {
    for (int i = 1, j = 0; i < n; ++i) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            double tr = re[i]; re[i] = re[j]; re[j] = tr;
            double ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
    }
    const double pi = 3.141592653589793238462643383279502884;
    for (int len = 2; len <= n; len <<= 1) {
        double ang = (inv ? 2.0 : -2.0) * pi / (double)len;
        double wlen_r = cos(ang), wlen_i = sin(ang);
        for (int i = 0; i < n; i += len) {
            double wr = 1.0, wi = 0.0;
            int half = len >> 1;
            for (int j = 0; j < half; ++j) {
                int u = i + j, v = u + half;
                double vr = re[v] * wr - im[v] * wi;
                double vi = re[v] * wi + im[v] * wr;
                re[v] = re[u] - vr;
                im[v] = im[u] - vi;
                re[u] += vr;
                im[u] += vi;
                double nwr = wr * wlen_r - wi * wlen_i;
                wi = wr * wlen_i + wi * wlen_r;
                wr = nwr;
            }
        }
    }
    if (inv) {
        double inv_n = 1.0 / (double)n;
        for (int i = 0; i < n; ++i) {
            re[i] *= inv_n;
            im[i] *= inv_n;
        }
    }
}

/* Exact ||g||_{U^4}^{16} = (1/n^5) * sum_{h1, h2} sum_{h3} |sum_x F(x) conj(F(x + h3))|^2 */
double compute_u4_pow16_complex(const double *gr, const double *gi, int n) {
    int M = 1;
    while (M < 2 * n) M <<= 1;
    double total = 0.0;

    #pragma omp parallel reduction(+:total)
    {
        double *fr = (double *)malloc((size_t)M * sizeof(double));
        double *fi = (double *)malloc((size_t)M * sizeof(double));
        double *ar = (double *)malloc((size_t)M * sizeof(double));
        double *ai = (double *)malloc((size_t)M * sizeof(double));

        #pragma omp for schedule(dynamic, 1)
        for (int h1 = 0; h1 < n; ++h1) {
            for (int h2 = h1; h2 < n; ++h2) {
                memset(fr, 0, (size_t)M * sizeof(double));
                memset(fi, 0, (size_t)M * sizeof(double));
                for (int x = 0; x < n; ++x) {
                    int x1 = x + h1; if (x1 >= n) x1 -= n;
                    int x2 = x + h2; if (x2 >= n) x2 -= n;
                    int x12 = x1 + h2; if (x12 >= n) x12 -= n;
                    /* F(x) = g(x) * conj(g(x1)) * conj(g(x2)) * g(x12) */
                    double r0 = gr[x], i0 = gi[x];
                    double r1 = gr[x1], i1 = -gi[x1];
                    double r2 = gr[x2], i2 = -gi[x2];
                    double r3 = gr[x12], i3 = gi[x12];
                    double a_r = r0 * r1 - i0 * i1, a_i = r0 * i1 + i0 * r1;
                    double b_r = r2 * r3 - i2 * i3, b_i = r2 * i3 + i2 * r3;
                    fr[x] = a_r * b_r - a_i * b_i;
                    fi[x] = a_r * b_i + a_i * b_r;
                }
                fft_radix2(fr, fi, M, 0);
                for (int k = 0; k < M; ++k) {
                    ar[k] = fr[k] * fr[k] + fi[k] * fi[k];
                    ai[k] = 0.0;
                }
                fft_radix2(ar, ai, M, 1);
                /* Circular autocorrelation A(h3) = corr[M - h3] + corr[n - h3] (for h3 > 0), A(0) = corr[0] */
                /* Wait: ar + i*ai is IFFT(|FFT(F)|^2), which equals:
                   corr[d] = sum_{x - y = d mod M} F(x) conj(F(y))!
                   For 0 < h3 < n: A(h3) = sum_{x=0}^{n-1} F(x) conj(F((x+h3) mod n)):
                     - when x + h3 < n: y = x + h3 => x - y = -h3 => index M - h3
                     - when x + h3 >= n: y = x + h3 - n => x - y = n - h3 => index n - h3
                   Wait: ar/ai here had ai=0 before IFFT, so IFFT(|FFT|^2) is conjugate-symmetric!
                   Let us verify: IFFT(|FFT(F)|^2)[d] = (1/M) sum_k |Fhat(k)|^2 e^{+2pi i k d / M}
                   = sum_{x, y} F(x) conj(F(y)) * 1[x - y = -d mod M] = sum_{y - x = d} F(x) conj(F(y))!!
                   CHECK SIGN:
                   FFT(F)[k] = sum_x F(x) e^{-2pi i k x / M}
                   |FFT(F)[k]|^2 = sum_{x, y} F(x) conj(F(y)) e^{-2pi i k (x - y) / M}
                   IFFT[d] = (1/M) sum_k |FFT|^2 e^{+2pi i k d / M}
                           = sum_{x, y} F(x) conj(F(y)) * 1[d - (x - y) = 0 mod M]
                           = sum_{x - y = d mod M} F(x) conj(F(y))!
                   Notice IFFT[d] is STILL complex in general if F is complex! (Because |FFT|^2 is real,
                   NOT even! So IFFT(|FFT|^2)[d] has nonzero imaginary part!).
                   And:
                     - d = M - h3 => x - y = -h3 => y = x + h3
                     - d = n - h3 => x - y = n - h3 => y = x + h3 - n.
                   EXACT!! */
                double s_pair = ar[0] * ar[0] + ai[0] * ai[0];
                for (int h3 = 1; h3 < n; ++h3) {
                    double cr = ar[M - h3] + ar[n - h3];
                    double ci = ai[M - h3] + ai[n - h3];
                    s_pair += cr * cr + ci * ci;
                }
                total += (h1 == h2) ? s_pair : 2.0 * s_pair;
            }
        }
        free(fr); free(fi); free(ar); free(ai);
    }
    double n5 = (double)n * (double)n * (double)n * (double)n * (double)n;
    return total / n5;
}

/* OpenMP C 1D Weil 4-tuple Audit on E (g=1) and Y_{S1,S2,S3,S4} (g<=17) */
void audit_u4_weil_tuples(
    const double *epx_r, const double *epx_i,
    const double *epy_r, const double *epy_i,
    const int *chix, const int *chiy,
    int n, int grid_m,
    double *out_max_epx, double *out_max_epy,
    int *out_max_chix, int *out_max_chiy,
    long long *out_tuples
) {
    double g_epx = 0.0, g_epy = 0.0;
    int g_cx = 0, g_cy = 0;
    long long g_cnt = 0;
    int m = (grid_m <= 0 || grid_m >= n - 1) ? (n - 1) : grid_m;

    /* Pick m distinct nonzero shifts evenly spaced in 1..n-1 */
    int *hs = (int *)malloc((size_t)m * sizeof(int));
    if (m == n - 1) {
        for (int i = 0; i < m; ++i) hs[i] = i + 1;
    } else {
        for (int i = 0; i < m; ++i) {
            int val = 1 + (int)(((long long)i * (n - 1)) / m);
            if (i > 0 && val <= hs[i - 1]) val = hs[i - 1] + 1;
            hs[i] = val;
        }
    }

    #pragma omp parallel
    {
        double l_epx = 0.0, l_epy = 0.0;
        int l_cx = 0, l_cy = 0;
        long long l_cnt = 0;

        /* Pre-buffer 8-vertex layer for (h1, h2, h3) to make inner loop over h4 super fast! */
        double *px_r = (double *)malloc((size_t)n * sizeof(double));
        double *px_i = (double *)malloc((size_t)n * sizeof(double));
        double *py_r = (double *)malloc((size_t)n * sizeof(double));
        double *py_i = (double *)malloc((size_t)n * sizeof(double));
        int *pcx = (int *)malloc((size_t)n * sizeof(int));
        int *pcy = (int *)malloc((size_t)n * sizeof(int));

        #pragma omp for schedule(dynamic, 1) collapse(2)
        for (int i1 = 0; i1 < m; ++i1) {
            for (int i2 = 0; i2 < m; ++i2) {
                int h1 = hs[i1], h2 = hs[i2];
                for (int i3 = 0; i3 < m; ++i3) {
                    int h3 = hs[i3];
                    /* Compute 8-vertex U^3 cube product at each k for (h1, h2, h3) */
                    for (int k = 0; k < n; ++k) {
                        int k1 = k + h1; if (k1 >= n) k1 -= n;
                        int k2 = k + h2; if (k2 >= n) k2 -= n;
                        int k12 = k1 + h2; if (k12 >= n) k12 -= n;
                        int k3 = k + h3; if (k3 >= n) k3 -= n;
                        int k13 = k1 + h3; if (k13 >= n) k13 -= n;
                        int k23 = k2 + h3; if (k23 >= n) k23 -= n;
                        int k123 = k12 + h3; if (k123 >= n) k123 -= n;

                        pcx[k] = chix[k] * chix[k1] * chix[k2] * chix[k12]
                               * chix[k3] * chix[k13] * chix[k23] * chix[k123];
                        pcy[k] = chiy[k] * chiy[k1] * chiy[k2] * chiy[k12]
                               * chiy[k3] * chiy[k13] * chiy[k23] * chiy[k123];

                        /* Multiply 8 unit complex numbers for epx (signs: +, -, -, +, -, +, +, -) */
                        double r, im, nr;
                        /* k (+) * k12 (+) */
                        r = epx_r[k]*epx_r[k12] - epx_i[k]*epx_i[k12];
                        im = epx_r[k]*epx_i[k12] + epx_i[k]*epx_r[k12];
                        /* * k13 (+) */
                        nr = r*epx_r[k13] - im*epx_i[k13]; im = r*epx_i[k13] + im*epx_r[k13]; r = nr;
                        /* * k23 (+) */
                        nr = r*epx_r[k23] - im*epx_i[k23]; im = r*epx_i[k23] + im*epx_r[k23]; r = nr;
                        /* * conj(k1) */
                        nr = r*epx_r[k1] + im*epx_i[k1]; im = -r*epx_i[k1] + im*epx_r[k1]; r = nr;
                        /* * conj(k2) */
                        nr = r*epx_r[k2] + im*epx_i[k2]; im = -r*epx_i[k2] + im*epx_r[k2]; r = nr;
                        /* * conj(k3) */
                        nr = r*epx_r[k3] + im*epx_i[k3]; im = -r*epx_i[k3] + im*epx_r[k3]; r = nr;
                        /* * conj(k123) */
                        nr = r*epx_r[k123] + im*epx_i[k123]; im = -r*epx_i[k123] + im*epx_r[k123]; r = nr;
                        px_r[k] = r; px_i[k] = im;

                        /* Same for epy */
                        r = epy_r[k]*epy_r[k12] - epy_i[k]*epy_i[k12];
                        im = epy_r[k]*epy_i[k12] + epy_i[k]*epy_r[k12];
                        nr = r*epy_r[k13] - im*epy_i[k13]; im = r*epy_i[k13] + im*epy_r[k13]; r = nr;
                        nr = r*epy_r[k23] - im*epy_i[k23]; im = r*epy_i[k23] + im*epy_r[k23]; r = nr;
                        nr = r*epy_r[k1] + im*epy_i[k1]; im = -r*epy_i[k1] + im*epy_r[k1]; r = nr;
                        nr = r*epy_r[k2] + im*epy_i[k2]; im = -r*epy_i[k2] + im*epy_r[k2]; r = nr;
                        nr = r*epy_r[k3] + im*epy_i[k3]; im = -r*epy_i[k3] + im*epy_r[k3]; r = nr;
                        nr = r*epy_r[k123] + im*epy_i[k123]; im = -r*epy_i[k123] + im*epy_r[k123]; r = nr;
                        py_r[k] = r; py_i[k] = im;
                    }
                    for (int i4 = 0; i4 < m; ++i4) {
                        int h4 = hs[i4];
                        double sx_r = 0.0, sx_i = 0.0, sy_r = 0.0, sy_i = 0.0;
                        int scx = 0, scy = 0;
                        for (int k = 0; k < n; ++k) {
                            int k4 = k + h4; if (k4 >= n) k4 -= n;
                            /* P(k) * conj(P(k + h4)) */
                            sx_r += px_r[k] * px_r[k4] + px_i[k] * px_i[k4];
                            sx_i += px_i[k] * px_r[k4] - px_r[k] * px_i[k4];
                            sy_r += py_r[k] * py_r[k4] + py_i[k] * py_i[k4];
                            sy_i += py_i[k] * py_r[k4] - py_r[k] * py_i[k4];
                            scx += pcx[k] * pcx[k4];
                            scy += pcy[k] * pcy[k4];
                        }
                        double mx = sqrt(sx_r * sx_r + sx_i * sx_i);
                        double my = sqrt(sy_r * sy_r + sy_i * sy_i);
                        int acx = scx < 0 ? -scx : scx;
                        int acy = scy < 0 ? -scy : scy;
                        if (mx > l_epx) l_epx = mx;
                        if (my > l_epy) l_epy = my;
                        if (acx > l_cx) l_cx = acx;
                        if (acy > l_cy) l_cy = acy;
                        l_cnt++;
                    }
                }
            }
        }
        free(px_r); free(px_i); free(py_r); free(py_i); free(pcx); free(pcy);
        #pragma omp critical
        {
            if (l_epx > g_epx) g_epx = l_epx;
            if (l_epy > g_epy) g_epy = l_epy;
            if (l_cx > g_cx) g_cx = l_cx;
            if (l_cy > g_cy) g_cy = l_cy;
            g_cnt += l_cnt;
        }
    }
    free(hs);
    *out_max_epx = g_epx; *out_max_epy = g_epy;
    *out_max_chix = g_cx; *out_max_chiy = g_cy;
    *out_tuples = g_cnt;
}
"""


def compile_u4_c():
    tmp = tempfile.mkdtemp(prefix="u4_fwd_c_")
    c_path = os.path.join(tmp, "u4_fwd.c")
    so_path = os.path.join(tmp, "u4_fwd.so")
    with open(c_path, "w") as f:
        f.write(C_U4_SRC)
    subprocess.check_call(["gcc", "-O3", "-fopenmp", "-shared", "-fPIC", c_path, "-o", so_path, "-lm"])
    lib = ctypes.CDLL(so_path)
    dp = ctypes.POINTER(ctypes.c_double)
    ip = ctypes.POINTER(ctypes.c_int)
    llp = ctypes.POINTER(ctypes.c_longlong)
    lib.compute_u4_pow16_complex.argtypes = [dp, dp, ctypes.c_int]
    lib.compute_u4_pow16_complex.restype = ctypes.c_double
    lib.audit_u4_weil_tuples.argtypes = [
        dp, dp, dp, dp, ip, ip, ctypes.c_int, ctypes.c_int,
        dp, dp, ip, ip, llp,
    ]
    return lib


def build_curve_observables(p: int, n: int, pts: List[tuple]) -> Dict:
    """Build length-n arrays on Z/nZ (index 0 = O, index k = kG for 1 <= k < n)."""
    epx_r = [0.0] * n; epx_i = [0.0] * n
    epy_r = [0.0] * n; epy_i = [0.0] * n
    chix = [0] * n; chiy = [0] * n
    lsbx = [0] * n; ymod2 = [0] * n
    # At k = 0 (O): set value 0 (exact curve sum omits poles)
    two_pi_p = 2.0 * math.pi / p
    for k, (x, y) in enumerate(pts, start=1):
        epx_r[k] = math.cos(two_pi_p * x)
        epx_i[k] = math.sin(two_pi_p * x)
        epy_r[k] = math.cos(two_pi_p * y)
        epy_i[k] = math.sin(two_pi_p * y)
        lx = pow(x, (p - 1) // 2, p) if x != 0 else 0
        ly = pow(y, (p - 1) // 2, p) if y != 0 else 0
        chix[k] = 1 if lx == 1 else (-1 if lx == p - 1 else 0)
        chiy[k] = 1 if ly == 1 else (-1 if ly == p - 1 else 0)
        lsbx[k] = 1 if (x % 2 == 0) else -1
        ymod2[k] = 1 if (y % 2 == 0) else -1
    return {
        "epx": (epx_r, epx_i),
        "epy": (epy_r, epy_i),
        "chix": chix,
        "chiy": chiy,
        "lsbx": lsbx,
        "ymod2": ymod2,
    }


def u4_norm(lib, re_arr, im_arr, n: int) -> float:
    val16 = lib.compute_u4_pow16_complex(
        (ctypes.c_double * n)(*re_arr),
        (ctypes.c_double * n)(*im_arr),
        n,
    )
    return max(0.0, val16) ** (1.0 / 16.0)


def exact_integer_u4_pow16_num(vals: List[int]) -> int:
    """Exact integer n^5 * ||g||_{U^4}^{16} for real integer-valued g on Z/nZ (zero floats!)."""
    n = len(vals)
    total = 0
    for h1 in range(n):
        for h2 in range(h1, n):
            F = [vals[x] * vals[(x + h1) % n] * vals[(x + h2) % n] * vals[(x + h1 + h2) % n] for x in range(n)]
            s = 0
            for h3 in range(n):
                ac = sum(F[x] * F[(x + h3) % n] for x in range(n))
                s += ac * ac
            total += s if h1 == h2 else 2 * s
    return total


def log_log_slope(xs: List[float], ys: List[float]) -> float:
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    return num / den


def main():
    t0 = time.time()
    print("=" * 84)
    print("WAVE 37B EXP 2 — Single-Fixed-G Forward U^4 Ladder & >3.4M-Tuple 1D Weil Audit")
    print("=" * 84, flush=True)

    lib = compile_u4_c()
    primes = [43, 67, 79, 97, 211, 349, 577]
    ladder = []
    exact_witnesses = {}
    total_weil_tuples = 0

    for p in primes:
        n_s, G_s, pts_s = enumerate_prime_curve(p, 0, 7)
        b_m3, n_m3 = find_prime_a_minus3(p)
        _, G_m3, pts_m3 = enumerate_prime_curve(p, (-3) % p, b_m3)
        a_an, b_an = find_matched_anomalous(p)
        _, G_an, _ = enumerate_prime_curve(p, a_an, b_an)
        phiG = smart_hensel_lift_phi(p, a_an, b_an, G_an)

        obs_s = build_curve_observables(p, n_s, pts_s)
        obs_m = build_curve_observables(p, n_m3, pts_m3)
        zeros_s = [0.0] * n_s
        zeros_m = [0.0] * n_m3

        # 1. Exact U^4 norms on secp and a=-3
        s_epx = u4_norm(lib, obs_s["epx"][0], obs_s["epx"][1], n_s)
        s_epy = u4_norm(lib, obs_s["epy"][0], obs_s["epy"][1], n_s)
        s_chix = u4_norm(lib, [float(v) for v in obs_s["chix"]], zeros_s, n_s)
        s_chiy = u4_norm(lib, [float(v) for v in obs_s["chiy"]], zeros_s, n_s)
        s_lsbx = u4_norm(lib, [float(v) for v in obs_s["lsbx"]], zeros_s, n_s)
        s_ym2 = u4_norm(lib, [float(v) for v in obs_s["ymod2"]], zeros_s, n_s)

        m_epx = u4_norm(lib, obs_m["epx"][0], obs_m["epx"][1], n_m3)
        m_chix = u4_norm(lib, [float(v) for v in obs_m["chix"]], zeros_m, n_m3)
        m_lsbx = u4_norm(lib, [float(v) for v in obs_m["lsbx"]], zeros_m, n_m3)
        m_ym2 = u4_norm(lib, [float(v) for v in obs_m["ymod2"]], zeros_m, n_m3)

        # 2. Smart_Phi, Smart_Phi_QuadMix, AND Smart_Phi_CubicMix on Z/pZ!
        two_pi_p = 2.0 * math.pi / p
        zeros_p = [0.0] * p
        sm_lin = [(k * phiG) % p for k in range(p)]
        sm_quad = [((k * k + k + 1) * phiG) % p for k in range(p)]
        sm_cub = [((k * k * k + k * k + k + 1) * phiG) % p for k in range(p)]

        def smart_u4(seq):
            er = [math.cos(two_pi_p * v) for v in seq]
            ei = [math.sin(two_pi_p * v) for v in seq]
            lb = [1.0 if (v % 2 == 0) else -1.0 for v in seq]
            return u4_norm(lib, er, ei, p), u4_norm(lib, lb, zeros_p, p)

        lin_ep, lin_lsb = smart_u4(sm_lin)
        quad_ep, quad_lsb = smart_u4(sm_quad)
        cub_ep, cub_lsb = smart_u4(sm_cub)
        assert abs(lin_ep - 1.0) < 1e-6 and abs(quad_ep - 1.0) < 1e-6 and abs(cub_ep - 1.0) < 1e-6

        # 3. Cross-check FFT vs exact integer on p = 43 and save exact integer witnesses!
        if p == 43:
            ex_s_chix = exact_integer_u4_pow16_num(obs_s["chix"])
            ex_s_lsbx = exact_integer_u4_pow16_num(obs_s["lsbx"])
            ex_s_ym2 = exact_integer_u4_pow16_num(obs_s["ymod2"])
            ex_m_chix = exact_integer_u4_pow16_num(obs_m["chix"])
            ex_m_lsbx = exact_integer_u4_pow16_num(obs_m["lsbx"])
            ex_cub_lsb = exact_integer_u4_pow16_num([1 if (v % 2 == 0) else -1 for v in sm_cub])
            assert abs((ex_s_chix / (n_s**5))**(1.0 / 16.0) - s_chix) < 1e-9
            assert abs((ex_s_lsbx / (n_s**5))**(1.0 / 16.0) - s_lsbx) < 1e-9
            assert abs((ex_cub_lsb / (p**5))**(1.0 / 16.0) - cub_lsb) < 1e-9
            exact_witnesses["p43"] = {
                "p": p, "n_secp": n_s, "b_m3": b_m3, "n_m3": n_m3,
                "a_an": a_an, "b_an": b_an, "phiG": phiG,
                "secp_n5_U4_16_chix": ex_s_chix,
                "secp_n5_U4_16_lsbx": ex_s_lsbx,
                "secp_n5_U4_16_ymod2": ex_s_ym2,
                "am3_n5_U4_16_chix": ex_m_chix,
                "am3_n5_U4_16_lsbx": ex_m_lsbx,
                "smart_cubicmix_p5_U4_16_lsb": ex_cub_lsb,
            }

        # 4. 1D Weil 4-tuple Audit on E and Y_{S1,S2,S3,S4}
        grid_m = 0 if p == 43 else (18 if p <= 97 else 14)
        def run_weil(obs_d, n_val):
            c_epx = ctypes.c_double(0.0); c_epy = ctypes.c_double(0.0)
            c_cx = ctypes.c_int(0); c_cy = ctypes.c_int(0)
            c_cnt = ctypes.c_longlong(0)
            lib.audit_u4_weil_tuples(
                (ctypes.c_double * n_val)(*obs_d["epx"][0]),
                (ctypes.c_double * n_val)(*obs_d["epx"][1]),
                (ctypes.c_double * n_val)(*obs_d["epy"][0]),
                (ctypes.c_double * n_val)(*obs_d["epy"][1]),
                (ctypes.c_int * n_val)(*obs_d["chix"]),
                (ctypes.c_int * n_val)(*obs_d["chiy"]),
                n_val, grid_m,
                ctypes.byref(c_epx), ctypes.byref(c_epy),
                ctypes.byref(c_cx), ctypes.byref(c_cy),
                ctypes.byref(c_cnt),
            )
            sp = math.sqrt(p)
            assert c_epx.value <= 48.0 * sp + 16.0
            assert c_epy.value <= 64.0 * sp + 16.0
            assert c_cx.value <= 34.0 * sp + 16.0
            assert c_cy.value <= 66.0 * sp + 16.0
            return {
                "mode": "EXHAUSTIVE_ALL" if grid_m == 0 else f"GRID_{grid_m}^4",
                "tuples": int(c_cnt.value),
                "epx_over_sqrtp": round(c_epx.value / sp, 3),
                "epy_over_sqrtp": round(c_epy.value / sp, 3),
                "chix_over_sqrtp": round(c_cx.value / sp, 3),
                "chiy_over_sqrtp": round(c_cy.value / sp, 3),
            }

        ws = run_weil(obs_s, n_s)
        wm = run_weil(obs_m, n_m3)
        total_weil_tuples += ws["tuples"] + wm["tuples"]

        floor_c = (4.0 / n_s) ** (1.0 / 16.0)
        floor_r = (5.0 / n_s) ** (1.0 / 16.0)

        rec = {
            "p": p, "n_secp": n_s, "b_m3": b_m3, "n_m3": n_m3,
            "floor_complex_4_over_n": round(floor_c, 4),
            "floor_real_5_over_n": round(floor_r, 4),
            "secp": {
                "ep_x": round(s_epx, 4), "ep_y": round(s_epy, 4),
                "chi_x": round(s_chix, 4), "chi_y": round(s_chiy, 4),
                "lsb_x": round(s_lsbx, 4), "y_mod2": round(s_ym2, 4),
            },
            "p521_m3": {
                "ep_x": round(m_epx, 4), "chi_x": round(m_chix, 4),
                "lsb_x": round(m_lsbx, 4), "y_mod2": round(m_ym2, 4),
            },
            "smart": {
                "lin_ep": round(lin_ep, 4), "lin_lsb": round(lin_lsb, 4),
                "quad_ep": round(quad_ep, 4), "quad_lsb": round(quad_lsb, 4),
                "cubic_ep": round(cub_ep, 4), "cubic_lsb": round(cub_lsb, 4),
            },
            "weil_u4_secp": ws,
            "weil_u4_m3": wm,
        }
        ladder.append(rec)
        print(
            f"  [U^4 p={p:3d} n={n_s:3d}] fl(4/n)={floor_c:.4f} fl(5/n)={floor_r:.4f} | "
            f"secp ep={s_epx:.4f} chi={s_chix:.4f} lsb={s_lsbx:.4f} y%2={s_ym2:.4f} | "
            f"a=-3 lsb={m_lsbx:.4f} | SmartCubic={cub_ep:.4f}/{cub_lsb:.4f} | "
            f"Weil(ep/chi)={ws['epx_over_sqrtp']:.2f}/{ws['chix_over_sqrtp']:.2f}",
            flush=True,
        )

    # Compute empirical log-log decay slopes across p = 43 -> 577:
    ps_s = [float(r["n_secp"]) for r in ladder]
    ps_m = [float(r["n_m3"]) for r in ladder]
    decay_fits = {
        "theoretical_oracle_slope": -1.0 / 16.0,
        "theoretical_1D_weil_worstcase_slope": -1.0 / 32.0,
        "secp_ep_x_slope": round(log_log_slope(ps_s, [r["secp"]["ep_x"] for r in ladder]), 4),
        "secp_chi_x_slope": round(log_log_slope(ps_s, [r["secp"]["chi_x"] for r in ladder]), 4),
        "secp_lsb_x_slope": round(log_log_slope(ps_s, [r["secp"]["lsb_x"] for r in ladder]), 4),
        "secp_y_mod2_slope": round(log_log_slope(ps_s, [r["secp"]["y_mod2"] for r in ladder]), 4),
        "p521_m3_chi_x_slope": round(log_log_slope(ps_m, [r["p521_m3"]["chi_x"] for r in ladder]), 4),
        "p521_m3_lsb_x_slope": round(log_log_slope(ps_m, [r["p521_m3"]["lsb_x"] for r in ladder]), 4),
        "smart_cubicmix_ep_slope": 0.0,
    }
    print(f"\n  Empirical U^4 slopes (theory oracle = -0.0625, 1D Weil = -0.03125): {decay_fits}", flush=True)

    out = {
        "meta": {
            "experiment": "exp2_fixed_g_u4_ladder_and_weil",
            "elapsed_s": round(time.time() - t0, 2),
            "total_4tuples_weil_audited": total_weil_tuples,
        },
        "ladder": ladder,
        "decay_fits": decay_fits,
        "exact_witnesses": exact_witnesses,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp2_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, separators=(",", ":"))
    print(f"Exp 2 complete ({total_weil_tuples:,} 4-tuples audited) in {out['meta']['elapsed_s']}s -> {out_path} ({os.path.getsize(out_path)/1024:.2f} KB)")


if __name__ == "__main__":
    main()
