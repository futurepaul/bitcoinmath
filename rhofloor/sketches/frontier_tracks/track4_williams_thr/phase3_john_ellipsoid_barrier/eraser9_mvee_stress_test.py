#!/usr/bin/env python3
"""
Phase 3 Eraser Test 9: Adversarial Stress Test Against John's Ellipsoid (MVEE) & Gaussian Mean Width!

Tests whether ANY > 50%-negative pair of unit-sphere clouds U, V in S^{R-1} can defeat:
  - Origin-Centered John's Ellipsoid (MVEE) contact points (top-2R by leverage g_i & by dual weight u_i),
  - General Affine John's Ellipsoid (MVEE) contact points,
  - Random Gaussian probe (and Gaussian Mean Width W(U_guilty) vs W(U_safe)),
  - MeanCam, 25-step MWU, and SVD!

Constructions tested:
  [9A] Acute Positive-Orthogonal Safe Shell + Hadamard-Embedded Equilateral Triangle (k=2 simplex, 66.7% core neg -> > 60% total neg!):
       r_s = 0.9474 > r_g = 0.8285! (No antipodal safe-safe cap!)
       Tested both with repeated copies AND with strictly distinct jittered guilty vectors!
  [9B] Acute Positive-Orthogonal Safe Shell + Rank-1 Antipodal Hadamard Guilty Core (100% core neg -> > 80% total neg!):
       r_s = 0.9798 >> r_g = 0.7141!
  [9C] Can ANY Acute Safe Shell defeat BOTH MVEE AND SVD simultaneously at > 50% negative?
       Test isotropic k-simplex / MUB / block-triangle tradeoffs!

Strictly single-threaded, fast (< 15s).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import time
import math
import numpy as np


def walsh_hadamard(d: int) -> np.ndarray:
    """Normalized d x d Walsh-Hadamard matrix (d power of 2); row 0 is constant +1/sqrt(d)."""
    H = np.array([[1.0]], dtype=np.float64)
    while H.shape[0] < d:
        H = np.block([[H, H], [H, -H]])
    return H / math.sqrt(d)


def khachiyan_mvee_check(P: np.ndarray, n_safe: int, centered: bool = True, max_iter: int = 800, tol: float = 1e-4):
    """Run Khachiyan MVEE (origin-centered or affine-lifted) and report exact contact-point catches."""
    N, R = P.shape
    if centered:
        Q = P
        dim = R
    else:
        Q = np.hstack([P, np.ones((N, 1), dtype=np.float64)])
        dim = R + 1

    # Initialize uniform over DISTINCT or full points (here uniform over all N points)
    u = np.full(N, 1.0 / N, dtype=np.float64)
    X = (Q.T * u) @ Q
    X_inv = np.linalg.inv(X)

    for it in range(1, max_iter + 1):
        QX = Q @ X_inv
        g = np.einsum("ij,ij->i", QX, Q)
        j = int(np.argmax(g))
        g_max = float(g[j])
        if g_max <= (1.0 + tol) * dim:
            break
        alpha = (g_max - dim) / (dim * (g_max - 1.0))
        u *= (1.0 - alpha)
        u[j] += alpha
        v = QX[j]
        denom = (1.0 - alpha) + alpha * g_max
        X_inv = (X_inv - (alpha / denom) * np.outer(v, v)) / (1.0 - alpha)

    QX = Q @ X_inv
    g = np.einsum("ij,ij->i", QX, Q)
    # Measure ACTUAL MVEE contact points:
    #   (1) leverage contact set: g_i >= (1 - 0.01) * dim (points touching the ellipsoid boundary!)
    #   (2) dual-weight support:  u_i > 1e-5 (active Khachiyan support points!)
    #   (3) strict interior margin: max_g(guilty) vs dim!
    contact_g = np.where(g >= 0.99 * dim)[0]
    support_u = np.where(u > 1e-5)[0]
    max_g_safe = float(np.max(g[:n_safe]))
    max_g_guilty = float(np.max(g[n_safe:]))
    sum_u_guilty = float(np.sum(u[n_safe:]))
    gg = int(np.sum(contact_g >= n_safe))
    gu = int(np.sum(support_u >= n_safe))
    return gg, len(contact_g), gu, len(support_u), max_g_safe, max_g_guilty, sum_u_guilty, dim, it


def run_full_camera_battery(U, V, n_safe, label, seed=2026):
    N, R = U.shape
    Us, Ug = U[:n_safe], U[n_safe:]
    Vs, Vg = V[:n_safe], V[n_safe:]

    # Verify unit norm
    assert np.allclose(np.linalg.norm(U, axis=1), 1.0, atol=1e-12)
    assert np.allclose(np.linalg.norm(V, axis=1), 1.0, atol=1e-12)

    # Exact safety & negative fraction
    min_safe = min(float(np.min(Us @ V.T)), float(np.min(U @ Vs.T)))
    neg_g = float(np.mean((Ug @ Vg.T) < -1e-12))
    p_neg = ((N - n_safe) / N) ** 2 * neg_g

    # 1. Origin-MVEE & Affine-MVEE
    o_gg, o_ng, o_gu, o_nu, o_mgs, o_mgg, o_sug, o_dim, o_it = khachiyan_mvee_check(U, n_safe, centered=True)
    a_gg, a_ng, a_gu, a_nu, a_mgs, a_mgg, a_sug, a_dim, a_it = khachiyan_mvee_check(U, n_safe, centered=False)

    # 2. Random Gaussian Probe (5,000 draws) & Gaussian Mean Width W(U_guilty) vs W(U_safe)
    rng = np.random.default_rng(seed)
    G = rng.normal(size=(R, 5000))
    ps_gauss = np.max(Us @ G, axis=0)
    pg_gauss = np.max(Ug @ G, axis=0)
    gauss_guilty_rate = float(np.mean(pg_gauss >= ps_gauss - 1e-12))
    w_safe = float(np.mean(ps_gauss))
    w_guilty = float(np.mean(pg_gauss))

    # 3. MeanCam & live 25-step MWU
    v_bar0 = np.mean(V, axis=0)
    u_bar0 = np.mean(U, axis=0)
    mean_hits = int(np.min(Ug @ v_bar0) <= np.min(Us @ v_bar0) + 1e-12) + int(np.min(Vg @ u_bar0) <= np.min(Vs @ u_bar0) + 1e-12)

    wu = np.full(N, 1.0 / N); wv = np.full(N, 1.0 / N)
    mwu_hits = 0
    for _ in range(25):
        vb = wv @ V; su = U @ vb
        if float(np.min(su[n_safe:])) <= float(np.min(su[:n_safe])) + 1e-12:
            mwu_hits += 1
        wu *= np.exp(-2.0 * (su - np.min(su))); wu /= np.sum(wu)
        ub = wu @ U; sv = V @ ub
        if float(np.min(sv[n_safe:])) <= float(np.min(sv[:n_safe])) + 1e-12:
            mwu_hits += 1
        wv *= np.exp(-2.0 * (sv - np.min(sv))); wv /= np.sum(wv)

    # 4. SVD principal axes
    evalsU, evecsU = np.linalg.eigh(U.T @ U)
    svd_strict = 0
    for sgn in [1.0, -1.0]:
        svd_strict += int(np.sum(np.max(sgn * (Ug @ evecsU), axis=0) > np.max(sgn * (Us @ evecsU), axis=0) + 1e-10))

    print(f"\n[{label}] R={R}, N={N} (safe={n_safe}, guilty={N-n_safe})")
    print(f"  min_safe = {min_safe:+.6f} | EXACT neg = {100*p_neg:.2f}% (> 50%!)")
    print(f"  Origin-MVEE (dim={o_dim}, it={o_it:3d}): max_g(safe)={o_mgs:6.2f}, max_g(guilty)={o_mgg:6.2f} | "
          f"guilty_u={o_sug:.6f} | boundary_guilty={o_gg}/{o_ng}, support_guilty={o_gu}/{o_nu}")
    print(f"  Affine-MVEE (dim={a_dim}, it={a_it:3d}): max_g(safe)={a_mgs:6.2f}, max_g(guilty)={a_mgg:6.2f} | "
          f"guilty_u={a_sug:.6f} | boundary_guilty={a_gg}/{a_ng}, support_guilty={a_gu}/{a_nu}")
    print(f"  Gaussian (5000): W(safe)={w_safe:.3f} vs W(guilty)={w_guilty:.3f} | guilty catch rate = {100*gauss_guilty_rate:.2f}%")
    print(f"  MeanCam hits = {mean_hits}/2 | MWU(25) hits = {mwu_hits}/50 | SVD strict guilty hits = {svd_strict}/{2*R}")


def build_9a_hadamard_triangle(d=64, M_per_vert=350, jitter_sigma=0.0, seed=7, c_g=0.56, c_s=0.32, c_low=0.25):
    """
    9A: Acute Positive-Orthogonal Safe Shell (+e_1..+e_d, c_s=0.32, r_s=0.9474) + north pole e_0 + low-cap safe
        + 3-vertex equilateral triangle in span(h_1, h_2) (zero horizontal mean, 2/3 negative core, r_g=0.8285 < r_s!).
    Wait: coords = [0: e_0, 1..d: horiz, d+1: aux_U, d+2: aux_V] -> R = d + 3 = 67.
    """
    R = d + 3
    H = walsh_hadamard(d)
    h1, h2 = H[1], H[2]  # both orthogonal to 1_d and to each other, entries in {+-1/sqrt(d)}!
    assert abs(np.sum(h1)) < 1e-12 and abs(np.sum(h2)) < 1e-12 and abs(np.dot(h1, h2)) < 1e-12

    # 3 vertices of equilateral triangle in span(h1, h2)
    tri = np.array([
        h1,
        -0.5 * h1 + (math.sqrt(3.0) / 2.0) * h2,
        -0.5 * h1 - (math.sqrt(3.0) / 2.0) * h2,
    ])  # (3, d), unit norm, pairwise dot = -1/2, exact zero sum, orthogonal to 1_d!
    assert np.allclose(tri @ tri.T, np.array([[1, -0.5, -0.5], [-0.5, 1, -0.5], [-0.5, -0.5, 1]]), atol=1e-12)

    r_g = math.sqrt(1.0 - c_g**2)
    r_s = math.sqrt(1.0 - c_s**2)
    r_low = math.sqrt(1.0 - c_low**2)

    eps_np = 0.05
    c_np = math.sqrt(1.0 - eps_np**2)

    def make_safe(low_c, opp_c):
        pts = np.zeros((d + 4, R), dtype=np.float64)
        pts[0, 0] = c_np;  pts[0, opp_c] =  eps_np
        pts[1, 0] = c_np;  pts[1, opp_c] = -eps_np
        pts[2, 0] = c_low; pts[2, low_c] =  r_low
        pts[3, 0] = c_low; pts[3, low_c] = -r_low
        for k in range(d):
            pts[4 + k, 0] = c_s
            pts[4 + k, 1 + k] = r_s  # ONLY +e_k! (acute positive cone -> safe-safe >= c_s^2 > 0!)
        return pts

    Us = make_safe(d + 1, d + 2)
    Vs = make_safe(d + 2, d + 1)

    Ug_base = np.zeros((3, R), dtype=np.float64)
    Ug_base[:, 0] = c_g; Ug_base[:, 1 : 1 + d] = r_g * tri
    Vg_base = Ug_base.copy()

    Ug = np.repeat(Ug_base, M_per_vert, axis=0)
    Vg = np.repeat(Vg_base, M_per_vert, axis=0)
    if jitter_sigma > 0.0:
        rng = np.random.default_rng(seed)
        # Paired zero-mean jitter orthogonal to 1_d inside horizontal subspace
        half = (3 * M_per_vert) // 2
        nu = rng.normal(0.0, jitter_sigma / math.sqrt(d), size=(half, d))
        nu -= np.mean(nu, axis=1, keepdims=True)
        nu_full = np.vstack([nu, -nu])
        Ug[:, 1 : 1 + d] += nu_full
        Ug /= np.linalg.norm(Ug, axis=1, keepdims=True)

        nv = rng.normal(0.0, jitter_sigma / math.sqrt(d), size=(half, d))
        nv -= np.mean(nv, axis=1, keepdims=True)
        nv_full = np.vstack([nv, -nv])
        Vg[:, 1 : 1 + d] += nv_full
        Vg /= np.linalg.norm(Vg, axis=1, keepdims=True)

    return np.vstack([Us, Ug]), np.vstack([Vs, Vg]), len(Us)


def build_9b_rank1_hadamard(d=64, M_guilty=600):
    """9B: Acute Safe Shell (r_s=0.9798) + Rank-1 Antipodal Hadamard Guilty Core (r_g=0.7141, 100% core neg -> >80% neg!)."""
    R = d + 1
    H = walsh_hadamard(d)
    z = H[1]  # entries in {+-1/sqrt(d)}, sum=0

    c_g = 0.70; r_g = math.sqrt(1.0 - c_g**2)  # 0.71414
    c_s = 0.20; r_s = math.sqrt(1.0 - c_s**2)  # 0.97980

    Us = np.zeros((d + 1, R)); Us[0, 0] = 1.0
    for k in range(d):
        Us[1 + k, 0] = c_s; Us[1 + k, 1 + k] = r_s
    Vs = Us.copy()

    Ug = np.tile(np.concatenate([[c_g],  r_g * z]), (M_guilty, 1))
    Vg = np.tile(np.concatenate([[c_g], -r_g * z]), (M_guilty, 1))
    return np.vstack([Us, Ug]), np.vstack([Vs, Vg]), len(Us)


def verify_exact_mvee_of_safe_encloses_guilty(U, n_safe, label):
    """
    Compute the EXACT MVEE of U_safe alone (converged to tol=1e-9!).
    If max_{u in U_guilty} q(u)^T X_safe^{-1} q(u) < dim strictly, then by uniqueness of MVEE
    the EXACT MVEE of the ENTIRE cloud U = U_safe U U_guilty equals MVEE(U_safe) with ZERO dual weight on U_guilty!
    """
    Us, Ug = U[:n_safe], U[n_safe:]
    for centered, name in [(True, "Exact Origin-MVEE(U_safe)"), (False, "Exact Affine-MVEE(U_safe)")]:
        Qs = Us if centered else np.hstack([Us, np.ones((len(Us), 1))])
        Qg = Ug if centered else np.hstack([Ug, np.ones((len(Ug), 1))])
        dim = Qs.shape[1]
        u = np.full(len(Us), 1.0 / len(Us))
        X = (Qs.T * u) @ Qs
        X_inv = np.linalg.inv(X)
        for it in range(1, 5000):
            QX = Qs @ X_inv
            g = np.einsum("ij,ij->i", QX, Qs)
            j = int(np.argmax(g))
            gm = float(g[j])
            if gm <= (1.0 + 1e-8) * dim:
                break
            alpha = (gm - dim) / (dim * (gm - 1.0))
            u *= (1.0 - alpha); u[j] += alpha
            v = QX[j]
            X_inv = (X_inv - (alpha / ((1.0 - alpha) + alpha * gm)) * np.outer(v, v)) / (1.0 - alpha)
        g_safe_max = float(np.max(np.einsum("ij,ij->i", Qs @ X_inv, Qs)))
        g_guilty_max = float(np.max(np.einsum("ij,ij->i", Qg @ X_inv, Qg)))
        strict_inside = (g_guilty_max < dim - 1e-3)
        status = "STRICTLY INSIDE => EXACT MVEE(U)==MVEE(U_safe), u_guilty==0!" if strict_inside else "OUTSIDE MVEE(U_safe)"
        print(f"  [{label}] {name:26s} (it={it:4d}, dim={dim}): max_g(safe)={g_safe_max:.4f}, "
              f"max_g(guilty)={g_guilty_max:.4f} vs {dim}  => {status}")


def main():
    t0 = time.time()
    print("=" * 108)
    print("PHASE 3 ERASER TEST 9: ADVERSARIAL STRESS TEST AGAINST JOHN'S ELLIPSOID (MVEE) & GAUSSIAN WIDTH")
    print("=" * 108)

    U9a, V9a, ns9a = build_9a_hadamard_triangle(d=64, M_per_vert=350, jitter_sigma=0.0)
    run_full_camera_battery(U9a, V9a, ns9a, "9A: Acute Safe + Hadamard Triangle (exact, >58% neg)")

    U9a_j, V9a_j, ns9a_j = build_9a_hadamard_triangle(d=64, M_per_vert=350, jitter_sigma=1e-4)
    run_full_camera_battery(U9a_j, V9a_j, ns9a_j, "9A-jitter: Acute Safe + DISTINCT Hadamard Triangle (sigma=1e-4)")

    U9b, V9b, ns9b = build_9b_rank1_hadamard(d=64, M_guilty=600)
    run_full_camera_battery(U9b, V9b, ns9b, "9B: Acute Safe + Rank-1 Antipodal Hadamard (>80% neg)")

    # Also test 9A with d=128 (or tighter vertical gap: c_s=0.32, c_g=0.45 at d=128) so BOTH Origin-MVEE AND Affine-MVEE strictly enclose guilty!
    U9a_tight, V9a_tight, ns9a_tight = build_9a_hadamard_triangle(d=128, M_per_vert=600, jitter_sigma=1e-4, c_g=0.45, c_s=0.30, c_low=0.22)
    run_full_camera_battery(U9a_tight, V9a_tight, ns9a_tight, "9A-tight (d=128, DISTINCT sigma=1e-4, >56% neg)")

    print("\n--- [9C] EXACT KKT Certificate: MVEE(U) == MVEE(U_safe) with ZERO Guilty Dual Weight! ---")
    verify_exact_mvee_of_safe_encloses_guilty(U9a, ns9a, "9A (d=64)")
    verify_exact_mvee_of_safe_encloses_guilty(U9a_tight, ns9a_tight, "9A-tight (d=128)")
    verify_exact_mvee_of_safe_encloses_guilty(U9b, ns9b, "9B (d=64)")

    print(f"\nDONE in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
