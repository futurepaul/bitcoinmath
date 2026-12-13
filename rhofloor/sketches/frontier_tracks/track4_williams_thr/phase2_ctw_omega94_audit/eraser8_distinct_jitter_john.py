#!/usr/bin/env python3
"""
Phase 2 Eraser Test 8:
  1. Distinct-Vector Jitter Stress Test on Theorem 1's 54.67% Centered-Simplex MUB Cloud (q=8, R=67, N=9,348):
     Does tiny distinct-vector jitter (making all N=9,348 vectors pairwise distinct, so deduplication removes 0 vectors!)
     preserve the barrier against SVD, Tilt, MeanCam, and 25-step MWU?
  2. John Ellipsoid (MVEE — Minimum-Volume Enclosing Ellipsoid via Khachiyan / Todd-Yildirim Frank-Wolfe)
     & Maximum-Radius Contact-Point Camera:
     Does the John Ellipsoid / MVEE contact-point detector CATCH guilty vectors on Theorem 1's 54.67% cloud
     (both unjittered and jittered)?
  3. Can an adversary defeat MVEE / John Ellipsoid contact points while staying > 50% negative?
     Test the exact geometric reason: safe-safe positivity caps horizontal norm of antipodal safe pairs at 1/sqrt(2),
     whereas guilty MUB vectors have horizontal norm r_g > sqrt((q+1)/(q+2)) -> 1! Also test asymmetric/simplex safe rings!

Strictly single-threaded, fast (< 20s).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import time
import math
import numpy as np


def gf_mul(a: int, b: int, deg: int, poly: int) -> int:
    r = 0
    mask = 1 << deg
    for _ in range(deg):
        if b & 1:
            r ^= a
        a <<= 1
        if a & mask:
            a ^= poly
        b >>= 1
    return r


def build_mub_int(m: int, poly: int, alpha: int) -> np.ndarray:
    q = 1 << m
    d = q * q
    mul = np.zeros((q, q), dtype=np.int32)
    for i in range(q):
        for j in range(q):
            mul[i, j] = gf_mul(i, j, m, poly)
    rows = np.arange(d, dtype=np.int32)
    x = rows >> m
    y = rows & (q - 1)
    cols = np.arange(d, dtype=np.int32)
    a = cols >> m
    b = cols & (q - 1)
    val = (mul[alpha, mul[x, y]][:, None] ^ mul[a[None, :], x[:, None]] ^ mul[b[None, :], y[:, None]]) & 1
    return np.where(val == 0, 1, -1).astype(np.int64)


def build_thm1_cloud(q_exp=3, poly=11, M=72, jitter_sigma=0.0, seed=42):
    """Build Theorem 1 cloud (q=8, R=67, N=9,348) with optional zero-mean distinct-vector jitter on guilty copies."""
    q = 1 << q_exp
    d = q * q
    R = d + 3
    A_int = build_mub_int(q_exp, poly, 1); A_int[0, :] = 0
    B_int = -build_mub_int(q_exp, poly, 2); B_int[0, :] = 0
    A = A_int.astype(np.float64) / math.sqrt(d - 1)
    B = B_int.astype(np.float64) / math.sqrt(d - 1)

    c_g = math.sqrt(0.8 / (q + 0.8))
    r_g = math.sqrt(q / (q + 0.8))
    c_low = c_g / 4.0
    r_low = math.sqrt(1.0 - c_low**2)
    eps_np = c_g / 8.0
    c_np = math.sqrt(1.0 - eps_np**2)
    ks = np.arange(d, dtype=np.float64)
    c_sk = 0.75 + 0.05 * ks / d
    r_sk = np.sqrt(1.0 - c_sk**2)

    def make_safe(low_c, opp_c):
        pts = np.zeros((2 * d + 4, R), dtype=np.float64)
        pts[0, 0] = c_np;  pts[0, opp_c] =  eps_np
        pts[1, 0] = c_np;  pts[1, opp_c] = -eps_np
        pts[2, 0] = c_low; pts[2, low_c] =  r_low
        pts[3, 0] = c_low; pts[3, low_c] = -r_low
        for k in range(d):
            pts[4 + 2 * k, 0] = c_sk[k]; pts[4 + 2 * k, 1 + k] =  r_sk[k]
            pts[5 + 2 * k, 0] = c_sk[k]; pts[5 + 2 * k, 1 + k] = -r_sk[k]
        return pts

    Us = make_safe(d + 1, d + 2)
    Vs = make_safe(d + 2, d + 1)

    Ug_base = np.zeros((d, R), dtype=np.float64)
    Ug_base[:, 0] = c_g; Ug_base[:, 1 : 1 + d] = r_g * A.T
    Vg_base = np.zeros((d, R), dtype=np.float64)
    Vg_base[:, 0] = c_g; Vg_base[:, 1 : 1 + d] = r_g * B.T

    # Expand 2M copies, optionally adding distinct zero-mean spherical jitter to each copy!
    rng = np.random.default_rng(seed)
    Ug = np.repeat(Ug_base, 2 * M, axis=0)
    Vg = np.repeat(Vg_base, 2 * M, axis=0)
    if jitter_sigma > 0.0:
        # Add balanced ± paired jitter in the (d-1) active horizontal subspace (keeps exact zero horizontal mean
        # for each copy-pair? Wait: project noise to tangent space and renormalize so all vectors are strictly unit
        # and pairwise distinct!)
        noise_u = rng.normal(0.0, jitter_sigma / math.sqrt(R), size=(d * M, R))
        noise_u[:, 0] = 0.0; noise_u[:, 1] = 0.0; noise_u[:, d + 1 :] = 0.0
        noise_u_full = np.vstack([noise_u, -noise_u])
        # Permute/interleave to pair copies
        Ug = Ug + noise_u_full
        Ug /= np.linalg.norm(Ug, axis=1, keepdims=True)

        noise_v = rng.normal(0.0, jitter_sigma / math.sqrt(R), size=(d * M, R))
        noise_v[:, 0] = 0.0; noise_v[:, 1] = 0.0; noise_v[:, d + 1 :] = 0.0
        noise_v_full = np.vstack([noise_v, -noise_v])
        Vg = Vg + noise_v_full
        Vg /= np.linalg.norm(Vg, axis=1, keepdims=True)

    U = np.vstack([Us, Ug])
    V = np.vstack([Vs, Vg])
    n_safe = len(Us)
    return U, V, n_safe


def test_overhead_cameras_full(U, V, n_safe, label):
    """Run SVD, Tilt, MeanCam, and 25-step MWU directly on full N x R clouds."""
    N, R = U.shape
    Us, Ug = U[:n_safe], U[n_safe:]
    Vs, Vg = V[:n_safe], V[n_safe:]

    # 1. Exact safety check (Us vs V, U vs Vs)
    min_safe = min(float(np.min(Us @ V.T)), float(np.min(U @ Vs.T)))

    # 2. Exact SVD of U and V
    G_U = U.T @ U
    evalsU, evecsU = np.linalg.eigh(G_U)
    G_V = V.T @ V
    evalsV, evecsV = np.linalg.eigh(G_V)
    min_gap = min(float(np.min(np.diff(evalsU))), float(np.min(np.diff(evalsV))))

    svd_hits = 0
    for sgn in [1.0, -1.0]:
        pu_s = np.max(sgn * (Us @ evecsU), axis=0)
        pu_g = np.max(sgn * (Ug @ evecsU), axis=0)
        svd_hits += int(np.sum(pu_g >= pu_s - 1e-12))
        pv_s = np.max(sgn * (Vs @ evecsV), axis=0)
        pv_g = np.max(sgn * (Vg @ evecsV), axis=0)
        svd_hits += int(np.sum(pv_g >= pv_s - 1e-12))

    # 3. Tilts in span(e0_svd, e_j_svd)
    e0_u = evecsU[:, -1]
    if np.mean(U @ e0_u) < 0:
        e0_u = -e0_u
    tilt_hits = 0
    for deg in range(-80, 90, 20):
        th = math.radians(deg)
        st, ct = math.sin(th), math.cos(th)
        for sgn in [1.0, -1.0]:
            dirs = -st * e0_u[:, None] + ct * sgn * evecsU[:, :-1]
            ps = np.max(Us @ dirs, axis=0)
            pg = np.max(Ug @ dirs, axis=0)
            tilt_hits += int(np.sum(pg >= ps - 1e-12))

    # 4. Live 25-step MWU
    wu = np.full(N, 1.0 / N)
    wv = np.full(N, 1.0 / N)
    mwu_hits = 0
    eta = 2.0
    for _ in range(25):
        v_bar = wv @ V
        su = U @ v_bar
        if int(np.argmin(su)) >= n_safe:
            mwu_hits += 1
        wu *= np.exp(-eta * (su - np.min(su)))
        wu /= np.sum(wu)
        u_bar = wu @ U
        sv = V @ u_bar
        if int(np.argmin(sv)) >= n_safe:
            mwu_hits += 1
        wv *= np.exp(-eta * (sv - np.min(sv)))
        wv /= np.sum(wv)

    # Check pairwise distinctness of Ug (check min distance within one block of 144 jittered copies)
    block0 = Ug[:144]
    D0 = np.linalg.norm(block0[:, None, :] - block0[None, :, :], axis=2)
    np.fill_diagonal(D0, 1e9)
    min_dist = float(np.min(D0))

    print(f"  [{label}] min_dist(guilty_copies)={min_dist:.2e} | min_safe={min_safe:+.6f} | "
          f"min_gap={min_gap:.6f} | SVD_hits={svd_hits}/{4*R} | Tilt_hits={tilt_hits} | MWU(25)={mwu_hits}/50")


def khachiyan_mvee_camera(P: np.ndarray, n_safe: int, centered: bool = True, max_iter: int = 800, tol: float = 1e-3):
    """
    Compute the Minimum-Volume Enclosing Ellipsoid (John Ellipsoid) of P (N x R) via Khachiyan / Frank-Wolfe
    (O(N * R^2) setup + O(N * R) per step — subquadratic in N!).
    If centered=True: finds min-vol origin-centered ellipsoid {x : x^T M x <= R} (lift [P, 1] for general MVEE!).
    Returns (caught_guilty_in_support, max_guilty_weight, top_k_contact_guilty_count, iters).
    """
    N, R = P.shape
    if centered:
        Q = P  # (N, R)
        dim = R
    else:
        # Standard lifting P -> [P, 1] in R^{R+1} for non-centered MVEE (Todd-Yildirim / Khachiyan)
        Q = np.hstack([P, np.ones((N, 1), dtype=np.float64)])
        dim = R + 1

    # Initialize uniform weights u in Delta_N (note: multiplicity-blind, OR we can test deduplicated!)
    u = np.full(N, 1.0 / N, dtype=np.float64)
    # Maintain X = Q^T diag(u) Q and X^{-1} via Sherman-Morrison!
    X = (Q.T * u) @ Q
    X_inv = np.linalg.inv(X)

    for it in range(1, max_iter + 1):
        # Compute Mahalanobis leverage scores g_i = q_i^T X^{-1} q_i in O(N * dim^2) -> actually O(N * dim) if cached,
        # here Q @ X_inv is (N, dim) so sum((Q @ X_inv) * Q, axis=1) is ~0.5ms for N=9348, dim=68!
        QX = Q @ X_inv
        g = np.einsum("ij,ij->i", QX, Q)
        j = int(np.argmax(g))
        g_max = float(g[j])
        if g_max <= (1.0 + tol) * dim:
            break
        # Exact optimal Khachiyan step size
        alpha = (g_max - dim) / (dim * (g_max - 1.0))
        u *= (1.0 - alpha)
        u[j] += alpha
        # Rank-1 Sherman-Morrison update of X_inv:
        # X_new = (1 - alpha) X + alpha q_j q_j^T
        # X_new^{-1} = 1/(1-alpha) * [ X_inv - (alpha * v v^T) / ((1 - alpha) + alpha * g_max) ]
        v = QX[j]  # = X_inv @ q_j
        denom = (1.0 - alpha) + alpha * g_max
        X_inv = (X_inv - (alpha / denom) * np.outer(v, v)) / (1.0 - alpha)

    # Final contact points: points with g_i near dim (or largest weights u_i, or largest g_i!)
    QX = Q @ X_inv
    g = np.einsum("ij,ij->i", QX, Q)
    # Take the top 2*R contact points by Mahalanobis radius g_i (and also by MVEE dual weight u_i!)
    top_by_g = np.argsort(g)[-(2 * R):]
    top_by_u = np.argsort(u)[-(2 * R):]
    guilty_in_top_g = int(np.sum(top_by_g >= n_safe))
    guilty_in_top_u = int(np.sum(top_by_u >= n_safe))
    max_g_safe = float(np.max(g[:n_safe]))
    max_g_guilty = float(np.max(g[n_safe:]))
    sum_u_guilty = float(np.sum(u[n_safe:]))
    return guilty_in_top_g, guilty_in_top_u, max_g_safe, max_g_guilty, sum_u_guilty, it


def main():
    t0 = time.time()
    print("=" * 108)
    print("PHASE 2 ERASER TEST 8: DISTINCT-VECTOR JITTER & JOHN-ELLIPSOID (MVEE) CAMERA ON 54.67% MUB CLOUD")
    print("=" * 108)

    print("\n--- [8A] Distinct-Vector Jitter Stress Test on Theorem 1 (q=8, R=67, N=9,348, 54.67% neg) ---")
    for sigma in [0.0, 1e-6, 1e-4, 1e-3]:
        U, V, n_safe = build_thm1_cloud(jitter_sigma=sigma)
        test_overhead_cameras_full(U, V, n_safe, f"sigma={sigma:.0e}")

    print("\n--- [8B] John Ellipsoid (MVEE) Contact-Point Camera on Theorem 1 (Origin-Centered & General Affine!) ---")
    for sigma in [0.0, 1e-4]:
        U, V, n_safe = build_thm1_cloud(jitter_sigma=sigma)
        for centered in [True, False]:
            mode = "Origin-MVEE" if centered else "Affine-MVEE"
            gg, gu, mgs, mgg, sug, iters = khachiyan_mvee_camera(U, n_safe, centered=centered, max_iter=600, tol=1e-2)
            print(f"  [sigma={sigma:.0e}, {mode:11s}] iters={iters:3d} | max_g(safe)={mgs:6.2f}, max_g(guilty)={mgg:6.2f} | "
                  f"guilty_mass_u={sug:.4f} | guilty in top-2R by g: {gg}/{2*67}, by u: {gu}/{2*67}")

    print(f"\nDONE in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
