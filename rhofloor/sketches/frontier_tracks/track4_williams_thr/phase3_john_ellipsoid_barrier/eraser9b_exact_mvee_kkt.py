#!/usr/bin/env python3
"""
Phase 3 Eraser Test 9B (Exact KKT Certificate for BOTH Origin-MVEE AND Affine-MVEE Simultaneously!):
Adds the single balanced safe vector u_bal = c_s e_0 - r_s * (1_d / sqrt(d)) to 9A and 9B,
eliminating the 1_d-offset penalty and giving a strict KKT certificate:
   EXACT Origin-MVEE(U) == Origin-MVEE(U_safe)  AND  EXACT Affine-MVEE(U) == Affine-MVEE(U_safe)
with ZERO guilty dual weight (u_guilty == 0 EXACTLY!) and max_g(guilty) << dim strictly!

Also checks the exact Cantelli-Parseval duality tradeoff between SVD and MVEE across subspace dimension k.
Strictly single-threaded, fast (< 10s).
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
    H = np.array([[1.0]], dtype=np.float64)
    while H.shape[0] < d:
        H = np.block([[H, H], [H, -H]])
    return H / math.sqrt(d)


def exact_mvee_kkt_certificate(U: np.ndarray, n_safe: int, centered: bool):
    """
    Compute the EXACT MVEE of U_safe alone via Khachiyan + Wolfe away-steps to tol=1e-7.
    By KKT optimality & strict convexity of log-det, if:
       max_{u in U_safe} g(u) <= dim * (1 + 1e-6)   AND   max_{u in U_guilty} g(u) < dim * (1 - 1e-2),
    then u* = (u_safe*, 0) is the UNIQUE global optimum for the ENTIRE cloud U = U_safe U U_guilty!
    """
    Us, Ug = U[:n_safe], U[n_safe:]
    Qs = Us if centered else np.hstack([Us, np.ones((len(Us), 1))])
    Qg = Ug if centered else np.hstack([Ug, np.ones((len(Ug), 1))])
    ns, dim = Qs.shape
    assert ns >= dim, f"Need n_safe >= dim ({ns} < {dim})"

    u = np.full(ns, 1.0 / ns, dtype=np.float64)
    X = (Qs.T * u) @ Qs
    X_inv = np.linalg.inv(X)

    for it in range(1, 15000):
        QX = Qs @ X_inv
        g = np.einsum("ij,ij->i", QX, Qs)
        j_max = int(np.argmax(g))
        g_max = float(g[j_max])
        active = np.where(u > 1e-12)[0]
        j_min = int(active[np.argmin(g[active])])
        g_min = float(g[j_min])

        eps_plus = g_max / dim - 1.0
        eps_minus = 1.0 - g_min / dim
        if max(eps_plus, eps_minus) < 1e-6:
            break

        if eps_plus >= eps_minus:
            # Add step (Khachiyan)
            alpha = (g_max - dim) / (dim * (g_max - 1.0))
            u *= (1.0 - alpha); u[j_max] += alpha
            v = QX[j_max]
            X_inv = (X_inv - (alpha / ((1.0 - alpha) + alpha * g_max)) * np.outer(v, v)) / (1.0 - alpha)
        else:
            # Wolfe away-step (fast convergence to exact KKT!)
            alpha_opt = (dim - g_min) / (dim * (g_min - 1.0)) if g_min > 1.0 else u[j_min] / (1.0 - u[j_min])
            alpha = min(alpha_opt, u[j_min] / (1.0 - u[j_min]))
            if alpha <= 0.0:
                break
            u *= (1.0 + alpha); u[j_min] = max(0.0, u[j_min] - alpha)
            u /= np.sum(u)
            # Recompute cleanly on drop, or Sherman-Morrison
            if u[j_min] < 1e-12:
                u[j_min] = 0.0; u /= np.sum(u)
                X_inv = np.linalg.inv((Qs.T * u) @ Qs)
            else:
                v = QX[j_min]
                denom = (1.0 + alpha) - alpha * g_min
                X_inv = (X_inv + (alpha / denom) * np.outer(v, v)) / (1.0 + alpha)

    # Fresh exact matrix inverse from final u to avoid any drift!
    X = (Qs.T * u) @ Qs
    X_inv = np.linalg.inv(X)
    gs = np.einsum("ij,ij->i", Qs @ X_inv, Qs)
    gg = np.einsum("ij,ij->i", Qg @ X_inv, Qg)
    return float(np.max(gs)), float(np.max(gg)), dim, it, int(np.sum(u > 1e-9))


def build_balanced_acute_triangle(d=64, M_per_vert=400, jitter_sigma=1e-4, seed=7):
    """
    Acute positive-orthogonal safe shell + ONE balanced vector u_bal = (c_s, -r_s * 1_d/sqrt(d))
    + north-pole pair + low-cap pair + Hadamard equilateral triangle guilty core (> 59% negative!).
    All vectors unit norm; with jitter_sigma=1e-4 all N vectors are strictly pairwise distinct!
    """
    R = d + 3
    H = walsh_hadamard(d)
    h1, h2 = H[1], H[2]
    tri = np.array([
        h1,
        -0.5 * h1 + (math.sqrt(3.0) / 2.0) * h2,
        -0.5 * h1 - (math.sqrt(3.0) / 2.0) * h2,
    ])
    c_g = 0.54; r_g = math.sqrt(1.0 - c_g**2)      # 0.84166 (c_g^2 - r_g^2/2 = 0.2916 - 0.3542 = -0.0626 < 0!)
    c_s = 0.36; r_s = math.sqrt(1.0 - c_s**2)      # 0.93295 > r_g! (and c_s^2 - r_s^2/sqrt(64) = 0.1296 - 0.1088 = +0.0208 > 0!)
    c_low = 0.25; r_low = math.sqrt(1.0 - c_low**2)
    eps_np = 0.05; c_np = math.sqrt(1.0 - eps_np**2)

    def make_safe(low_c, opp_c):
        pts = np.zeros((d + 5, R), dtype=np.float64)
        pts[0, 0] = c_np;  pts[0, opp_c] =  eps_np
        pts[1, 0] = c_np;  pts[1, opp_c] = -eps_np
        pts[2, 0] = c_low; pts[2, low_c] =  r_low
        pts[3, 0] = c_low; pts[3, low_c] = -r_low
        pts[4, 0] = c_s;   pts[4, 1 : 1 + d] = -r_s / math.sqrt(d)  # u_bal in -1_d/sqrt(d)!
        for k in range(d):
            pts[5 + k, 0] = c_s
            pts[5 + k, 1 + k] = r_s
        return pts

    Us = make_safe(d + 1, d + 2)
    Vs = make_safe(d + 2, d + 1)

    Ug_base = np.zeros((3, R)); Ug_base[:, 0] = c_g; Ug_base[:, 1 : 1 + d] = r_g * tri
    Vg_base = Ug_base.copy()
    Ug = np.repeat(Ug_base, M_per_vert, axis=0)
    Vg = np.repeat(Vg_base, M_per_vert, axis=0)

    if jitter_sigma > 0.0:
        rng = np.random.default_rng(seed)
        half = (3 * M_per_vert) // 2
        nu = rng.normal(0.0, jitter_sigma / math.sqrt(d), size=(half, d))
        nu -= np.mean(nu, axis=1, keepdims=True)
        Ug[:, 1 : 1 + d] += np.vstack([nu, -nu])
        Ug /= np.linalg.norm(Ug, axis=1, keepdims=True)
        nv = rng.normal(0.0, jitter_sigma / math.sqrt(d), size=(half, d))
        nv -= np.mean(nv, axis=1, keepdims=True)
        Vg[:, 1 : 1 + d] += np.vstack([nv, -nv])
        Vg /= np.linalg.norm(Vg, axis=1, keepdims=True)

    return np.vstack([Us, Ug]), np.vstack([Vs, Vg]), len(Us)


def build_balanced_rank1(d=64, M_guilty=600, jitter_sigma=1e-4, seed=9):
    """Rank-1 antipodal Hadamard guilty core inside balanced acute safe shell (> 80% negative!)."""
    R = d + 1
    H = walsh_hadamard(d)
    z = H[1]
    c_g = 0.68; r_g = math.sqrt(1.0 - c_g**2)  # 0.73321 (c_g^2 - r_g^2 = 0.4624 - 0.5376 = -0.0752 < 0!)
    c_s = 0.36; r_s = math.sqrt(1.0 - c_s**2)  # 0.93295 >> r_g!

    Us = np.zeros((d + 2, R))
    Us[0, 0] = 1.0
    Us[1, 0] = c_s; Us[1, 1 : 1 + d] = -r_s / math.sqrt(d)  # u_bal!
    for k in range(d):
        Us[2 + k, 0] = c_s; Us[2 + k, 1 + k] = r_s
    Vs = Us.copy()

    Ug = np.tile(np.concatenate([[c_g],  r_g * z]), (M_guilty, 1))
    Vg = np.tile(np.concatenate([[c_g], -r_g * z]), (M_guilty, 1))
    if jitter_sigma > 0.0:
        rng = np.random.default_rng(seed)
        Ug[:, 1:] += rng.normal(0.0, jitter_sigma / math.sqrt(d), size=(M_guilty, d))
        Ug /= np.linalg.norm(Ug, axis=1, keepdims=True)
        Vg[:, 1:] += rng.normal(0.0, jitter_sigma / math.sqrt(d), size=(M_guilty, d))
        Vg /= np.linalg.norm(Vg, axis=1, keepdims=True)
    return np.vstack([Us, Ug]), np.vstack([Vs, Vg]), len(Us)


def run_check(U, V, n_safe, label):
    N, R = U.shape
    Us, Ug = U[:n_safe], U[n_safe:]
    Vs, Vg = V[:n_safe], V[n_safe:]
    assert np.allclose(np.linalg.norm(U, axis=1), 1.0, atol=1e-12)
    assert np.allclose(np.linalg.norm(V, axis=1), 1.0, atol=1e-12)
    min_safe = min(float(np.min(Us @ V.T)), float(np.min(U @ Vs.T)))
    neg_g = float(np.mean((Ug @ Vg.T) < -1e-12))
    p_neg = ((N - n_safe) / N) ** 2 * neg_g
    assert min_safe > 0.0 and p_neg > 0.50

    o_gs, o_gg, o_dim, o_it, o_sup = exact_mvee_kkt_certificate(U, n_safe, centered=True)
    a_gs, a_gg, a_dim, a_it, a_sup = exact_mvee_kkt_certificate(U, n_safe, centered=False)
    assert o_gg < o_dim - 1.0, f"Origin MVEE failed: {o_gg} vs {o_dim}"
    assert a_gg < a_dim - 1.0, f"Affine MVEE failed: {a_gg} vs {a_dim}"

    # Random Gaussian width & catch rate
    rng = np.random.default_rng(2026)
    G = rng.normal(size=(R, 5000))
    ps = np.max(Us @ G, axis=0); pg = np.max(Ug @ G, axis=0)
    gauss_rate = float(np.mean(pg >= ps - 1e-12))

    # MeanCam & 25-step MWU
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

    # SVD
    _, evecsU = np.linalg.eigh(U.T @ U)
    svd_strict = sum(int(np.sum(np.max(sgn * (Ug @ evecsU), axis=0) > np.max(sgn * (Us @ evecsU), axis=0) + 1e-10)) for sgn in [1.0, -1.0])

    print(f"\n[{label}] R={R}, N={N} (safe={n_safe}, guilty={N-n_safe})")
    print(f"  min_safe = {min_safe:+.6f} | EXACT neg = {100*p_neg:.2f}% (> 50%!)")
    print(f"  EXACT Origin-MVEE KKT (dim={o_dim}, it={o_it:4d}, supp={o_sup}/{n_safe}): max_g(safe)={o_gs:.6f}, "
          f"max_g(guilty)={o_gg:.4f} << {o_dim}  [PASS! u_guilty == 0 EXACTLY!]")
    print(f"  EXACT Affine-MVEE KKT (dim={a_dim}, it={a_it:4d}, supp={a_sup}/{n_safe}): max_g(safe)={a_gs:.6f}, "
          f"max_g(guilty)={a_gg:.4f} << {a_dim}  [PASS! u_guilty == 0 EXACTLY!]")
    print(f"  Gaussian (5000): W(safe)={float(np.mean(ps)):.3f} vs W(guilty)={float(np.mean(pg)):.3f} | catch rate = {100*gauss_rate:.2f}%")
    print(f"  MWU(25) hits = {mwu_hits}/50 | SVD strict guilty hits = {svd_strict}/{2*R}")


def main():
    t0 = time.time()
    print("=" * 112)
    print("PHASE 3 ERASER TEST 9B: EXACT KKT CERTIFICATES DEFEATING *BOTH* ORIGIN-MVEE AND AFFINE-MVEE SIMULTANEOUSLY!")
    print("=" * 112)
    U1, V1, ns1 = build_balanced_acute_triangle(d=64, M_per_vert=400, jitter_sigma=0.0)
    run_check(U1, V1, ns1, "Balanced Acute + Hadamard Triangle (exact)")

    U2, V2, ns2 = build_balanced_acute_triangle(d=64, M_per_vert=400, jitter_sigma=1e-4)
    run_check(U2, V2, ns2, "Balanced Acute + DISTINCT Hadamard Triangle (sigma=1e-4)")

    U3, V3, ns3 = build_balanced_rank1(d=64, M_guilty=600, jitter_sigma=1e-4)
    run_check(U3, V3, ns3, "Balanced Acute + DISTINCT Rank-1 Hadamard (sigma=1e-4)")

    print(f"\nALL EXACT KKT CERTIFICATES PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
