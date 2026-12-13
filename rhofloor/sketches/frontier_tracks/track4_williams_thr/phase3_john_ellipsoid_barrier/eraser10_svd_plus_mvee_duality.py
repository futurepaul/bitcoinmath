#!/usr/bin/env python3
"""
Phase 4 Eraser Test 10: Can ANY > 50%-Negative Cloud Simultaneously Fool COMBINED (SVD + MVEE + MeanCam)?

Sweeps intermediate guilty subspace dimensions k in {2, 3, 4, 8, 15, 16, 32, 63} inside d=64
balanced acute safe shells (testing BOTH Hadamard-embedded incoherent subspaces AND coordinate-aligned
subspaces, BOTH regular k-simplices AND k-dim centered-simplex MUBs, AND non-uniform safe multiplicities M_s)!

Also verifies the exact algebraic impossibility theorem for incoherent k-dim guilty blocks inside flat acute shells:
  - SVD stealth forces r_g^2 < k/d  =>  c_g^2 / r_g^2 > d/k - 1;
  - >50% negative (Cantelli) forces c_g^2 / r_g^2 < 1/sqrt(k);
  - Simultaneous feasibility requires d < k + sqrt(k) (so k must be nearly full-dim d!),
  - While at k ~ d, safe-guilty + Cantelli forces r_s <= r_g, exposing the cloud to MVEE!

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


def build_centered_mub(m_exp: int, poly: int):
    """Build centered-simplex zero-mean MUB matrices A, B in R^{(q^2-1) x q^2} (dropping row 0)."""
    q = 1 << m_exp
    d0 = q * q
    mul = np.zeros((q, q), dtype=np.int32)
    for i in range(q):
        for j in range(q):
            mul[i, j] = gf_mul(i, j, m_exp, poly)
    rows = np.arange(d0, dtype=np.int32); x = rows >> m_exp; y = rows & (q - 1)
    cols = np.arange(d0, dtype=np.int32); a = cols >> m_exp; b = cols & (q - 1)

    def mub(alpha):
        val = (mul[alpha, mul[x, y]][:, None] ^ mul[a[None, :], x[:, None]] ^ mul[b[None, :], y[:, None]]) & 1
        return np.where(val == 0, 1.0, -1.0)

    A = mub(0)[1:, :] / math.sqrt(d0 - 1)     # (k, k+1) with k = q^2 - 1 (works for all q >= 2!)
    B = (-mub(1))[1:, :] / math.sqrt(d0 - 1)
    return A, B, q


def regular_simplex(k: int) -> np.ndarray:
    """Return (k+1) unit vectors in R^k forming a zero-mean isotropic regular k-simplex (pairwise dot = -1/k)."""
    # Standard recursive / QR construction from (k+1) x (k+1) centered identity
    M = np.eye(k + 1) - np.ones((k + 1, k + 1)) / (k + 1)
    # Columns of M have norm sqrt(k/(k+1)); orthonormal basis of 1^perp via QR
    Q, _ = np.linalg.qr(M[:, :k])
    V = Q.T @ M  # (k, k+1), cols have norm sqrt(k/(k+1))
    V /= np.linalg.norm(V, axis=0, keepdims=True)
    return V  # (k, k+1)


def exact_mvee_guilty_max_g(Us: np.ndarray, Ug: np.ndarray, centered: bool):
    """Compute exact KKT MVEE of U_safe and return (max_g(guilty), dim). If max_g(guilty) > dim, MVEE catches guilty!"""
    Qs = Us if centered else np.hstack([Us, np.ones((len(Us), 1))])
    Qg = Ug if centered else np.hstack([Ug, np.ones((len(Ug), 1))])
    ns, dim = Qs.shape
    u = np.full(ns, 1.0 / ns)
    X_inv = np.linalg.inv((Qs.T * u) @ Qs)
    for _ in range(1, 4000):
        QX = Qs @ X_inv
        g = np.einsum("ij,ij->i", QX, Qs)
        j_max = int(np.argmax(g)); g_max = float(g[j_max])
        act = np.where(u > 1e-12)[0]
        j_min = int(act[np.argmin(g[act])]); g_min = float(g[j_min])
        ep = g_max / dim - 1.0; em = 1.0 - g_min / dim
        if max(ep, em) < 1e-5:
            break
        if ep >= em:
            a = (g_max - dim) / (dim * (g_max - 1.0))
            u *= (1.0 - a); u[j_max] += a
            v = QX[j_max]
            X_inv = (X_inv - (a / ((1.0 - a) + a * g_max)) * np.outer(v, v)) / (1.0 - a)
        else:
            a_opt = (dim - g_min) / (dim * (g_min - 1.0)) if g_min > 1.0 else u[j_min] / (1.0 - u[j_min])
            a = min(a_opt, u[j_min] / (1.0 - u[j_min]))
            if a <= 0.0:
                break
            u *= (1.0 + a); u[j_min] = max(0.0, u[j_min] - a); u /= np.sum(u)
            if u[j_min] < 1e-12:
                u[j_min] = 0.0; u /= np.sum(u)
                X_inv = np.linalg.inv((Qs.T * u) @ Qs)
            else:
                v = QX[j_min]
                X_inv = (X_inv + (a / ((1.0 + a) - a * g_min)) * np.outer(v, v)) / (1.0 + a)
    X_inv = np.linalg.inv((Qs.T * u) @ Qs)
    gg = float(np.max(np.einsum("ij,ij->i", Qg @ X_inv, Qg)))
    return gg, dim


def evaluate_config(d, A_emb, B_emb, c_g, c_s, M_s, M_g, tag):
    """
    A_emb, B_emb: (d, m_g) unit horizontal guilty matrices in 1_d^perp (zero mean).
    Build balanced acute safe shell (M_s copies of each safe vector) + guilty (M_g copies of each guilty col).
    Return (feasible_safe, p_neg, svd_hits, o_gg, o_dim, a_gg, a_dim).
    """
    R = d + 3
    r_g = math.sqrt(1.0 - c_g**2)
    r_s = math.sqrt(1.0 - c_s**2)
    c_low = min(0.25, c_g / 2.0); r_low = math.sqrt(1.0 - c_low**2)
    eps_np = 0.05; c_np = math.sqrt(1.0 - eps_np**2)

    def make_safe(low_c, opp_c):
        pts = np.zeros((d + 5, R))
        pts[0, 0] = c_np;  pts[0, opp_c] =  eps_np
        pts[1, 0] = c_np;  pts[1, opp_c] = -eps_np
        pts[2, 0] = c_low; pts[2, low_c] =  r_low
        pts[3, 0] = c_low; pts[3, low_c] = -r_low
        pts[4, 0] = c_s;   pts[4, 1 : 1 + d] = -r_s / math.sqrt(d)
        for j in range(d):
            pts[5 + j, 0] = c_s; pts[5 + j, 1 + j] = r_s
        return pts

    Us = make_safe(d + 1, d + 2)
    Vs = make_safe(d + 2, d + 1)

    m_g = A_emb.shape[1]
    Ug = np.zeros((m_g, R)); Ug[:, 0] = c_g; Ug[:, 1 : 1 + d] = r_g * A_emb.T
    Vg = np.zeros((m_g, R)); Vg[:, 0] = c_g; Vg[:, 1 : 1 + d] = r_g * B_emb.T

    min_safe = min(float(np.min(Us @ Vs.T)), float(np.min(Us @ Vg.T)), float(np.min(Ug @ Vs.T)))
    if min_safe <= 1e-6:
        return False, 0.0, -1, 0.0, R, 0.0, R + 1

    neg_g = float(np.mean((Ug @ Vg.T) < -1e-12))
    N_s = M_s * len(Us)
    N_g = M_g * m_g
    p_neg = (N_g / (N_s + N_g)) ** 2 * neg_g

    # Exact Gram matrix G_U = M_s * Us^T Us + M_g * Ug^T Ug
    G_U = M_s * (Us.T @ Us) + M_g * (Ug.T @ Ug)
    _, evecsU = np.linalg.eigh(G_U)
    svd_hits = sum(
        int(np.sum(np.max(sgn * (Ug @ evecsU), axis=0) > np.max(sgn * (Us @ evecsU), axis=0) + 1e-10))
        for sgn in [1.0, -1.0]
    )

    o_gg, o_dim = exact_mvee_guilty_max_g(Us, Ug, centered=True)
    a_gg, a_dim = exact_mvee_guilty_max_g(Us, Ug, centered=False)
    return True, p_neg, svd_hits, o_gg, o_dim, a_gg, a_dim


def main():
    t0 = time.time()
    d = 64
    H = walsh_hadamard(d)  # H[1..63] is an orthonormal basis of 1_d^perp!

    print("=" * 116)
    print("PHASE 4 ERASER TEST 10: INTERMEDIATE-DIM SWEEP AGAINST COMBINED (SVD + ORIGIN-MVEE + AFFINE-MVEE) CAMERA")
    print("=" * 116)

    # [10A] Incoherent Hadamard-embedded k-simplices for k in {2, 3, 4, 8, 16, 32, 63}
    print("\n--- [10A] Incoherent Hadamard-Embedded Regular k-Simplices (d=64, tuned c_g just below 1/sqrt(k+1), min valid c_s) ---")
    any_combined_fool = False
    for k in [2, 3, 4, 8, 16, 32, 63]:
        S_k = regular_simplex(k)          # (k, k+1)
        A_emb = H[1 : 1 + k].T @ S_k      # (64, k+1), unit cols in 1_d^perp
        B_emb = A_emb.copy()
        # Optimal c_g: as large as possible while c_g^2 < r_g^2 / k <=> c_g < 1/sqrt(k+1)
        c_g = 0.96 / math.sqrt(k + 1)
        r_g = math.sqrt(1.0 - c_g**2)
        # Minimum safe c_s satisfying both u_bal safety (c_s^2 > r_s^2/sqrt(d) => c_s/r_s > d^{-1/4}) and safe-guilty
        max_neg_entry = float(np.max(-B_emb))
        t_req = max((d ** -0.25) + 0.01, (r_g / c_g) * max_neg_entry + 0.02)
        c_s = t_req / math.sqrt(1.0 + t_req**2)
        # Pick M_g large enough so p_neg > 0.52 (and test M_s=1 vs M_s=2!)
        neg_core = k / (k + 1)
        # Need (N_g / (N_s + N_g))^2 * neg_core >= 0.52
        rho_need = math.sqrt(0.52 / neg_core)
        M_s = 1
        N_s = 69
        M_g = max(1, int(math.ceil((rho_need / (1.0 - rho_need)) * N_s / (k + 1))))
        ok, p_neg, svd_h, o_gg, o_dim, a_gg, a_dim = evaluate_config(d, A_emb, B_emb, c_g, c_s, M_s, M_g, f"Simp-{k}")
        mvee_caught = (o_gg > o_dim) or (a_gg > a_dim)
        combined_caught = (svd_h > 0) or mvee_caught
        if ok and p_neg > 0.50 and not combined_caught:
            any_combined_fool = True
        print(f"  k={k:2d} (Simplex, neg_core={100*neg_core:5.1f}%): c_g={c_g:.3f} (r_g={r_g:.3f}), c_s={c_s:.3f} (r_s={math.sqrt(1-c_s**2):.3f}) | "
              f"p_neg={100*p_neg:5.2f}% | SVD={svd_h:3d} | OrigMVEE={o_gg:6.2f}/{o_dim} | AffMVEE={a_gg:6.2f}/{a_dim} -> CAUGHT={combined_caught}")

    # [10B] Centered-Simplex MUBs in k = 3 (q=2), k = 15 (q=4), k = 63 (q=8) — BOTH Incoherent Hadamard AND Coordinate-Aligned!
    print("\n--- [10B] Centered-Simplex MUBs (k=3, 15, 63) — Both Incoherent Hadamard AND Coordinate-Aligned Embeddings ---")
    mub_specs = [(1, 3), (2, 7), (3, 11)]  # q=2 (k=3), q=4 (k=15), q=8 (k=63)
    for m_exp, poly in mub_specs:
        A0, B0, q = build_centered_mub(m_exp, poly)
        k = q * q - 1
        # Choose c_g just below 1/sqrt(q + 2) so c_g^2 < r_g^2 / (q + 1)
        c_g = 0.95 / math.sqrt(q + 2)
        r_g = math.sqrt(1.0 - c_g**2)
        neg_core = (q + 1) / (2.0 * q)
        for emb_name in ["Hadamard-Incoh", "Coord-Aligned"]:
            if emb_name == "Hadamard-Incoh":
                A_emb = H[1 : 1 + k].T @ A0
                B_emb = H[1 : 1 + k].T @ B0
            else:
                A_emb = np.zeros((d, q * q)); A_emb[:k, :] = A0
                B_emb = np.zeros((d, q * q)); B_emb[:k, :] = B0
            max_neg_entry = max(float(np.max(-A_emb)), float(np.max(-B_emb)))
            t_req = max((d ** -0.25) + 0.01, (r_g / c_g) * max_neg_entry + 0.02)
            c_s = t_req / math.sqrt(1.0 + t_req**2)
            rho_need = math.sqrt(min(0.99, 0.505 / neg_core))
            M_g = max(1, int(math.ceil((rho_need / (1.0 - rho_need)) * 69 / (q * q))))
            ok, p_neg, svd_h, o_gg, o_dim, a_gg, a_dim = evaluate_config(d, A_emb, B_emb, c_g, c_s, 1, M_g, emb_name)
            mvee_caught = (o_gg > o_dim) or (a_gg > a_dim)
            combined_caught = (svd_h > 0) or mvee_caught
            if ok and p_neg > 0.50 and not combined_caught:
                any_combined_fool = True
            print(f"  k={k:2d} (MUB q={q}, {emb_name:14s}): c_g={c_g:.3f} (r_g={r_g:.3f}), c_s={c_s:.3f} (r_s={math.sqrt(1-c_s**2):.3f}) | "
                  f"p_neg={100*p_neg:5.2f}% | SVD={svd_h:3d} | OrigMVEE={o_gg:6.2f}/{o_dim} | AffMVEE={a_gg:6.2f}/{a_dim} -> CAUGHT={combined_caught}")

    # [10C] Try an adversarial NON-UNIFORM safe multiplicity attack on k=2 Hadamard triangle:
    # Increase M_s trying to push SVD hits -> 0 while keeping p_neg > 50%!
    print("\n--- [10C] Adversarial Multiplicity Sweep on k=2 Hadamard Triangle (Trying to Drown SVD While Keeping p_neg > 50%) ---")
    S2 = regular_simplex(2)
    A2 = H[1:3].T @ S2
    c_g = 0.54; c_s = 0.36
    # Max M_s/M_g ratio allowed for p_neg > 50%: (3*M_g / (69*M_s + 3*M_g))^2 * (2/3) > 0.5 => 3*M_g / (69*M_s) > 6.464!
    for ratio_label, M_s, M_g in [("p_neg=59.6%", 1, 400), ("p_neg=51.0% (edge)", 1, 165), ("p_neg=50.1% (razor edge)", 10, 1500)]:
        ok, p_neg, svd_h, o_gg, o_dim, a_gg, a_dim = evaluate_config(d, A2, A2, c_g, c_s, M_s, M_g, ratio_label)
        print(f"  [{ratio_label:24s}] M_s={M_s:2d}, M_g={M_g:4d} | p_neg={100*p_neg:5.2f}% | SVD={svd_h:3d} | "
              f"OrigMVEE={o_gg:6.2f}/{o_dim}, AffMVEE={a_gg:6.2f}/{a_dim} -> CAUGHT={(svd_h > 0) or (o_gg > o_dim) or (a_gg > a_dim)}")

    print(f"\nSUMMARY: Did ANY tested >50%-negative configuration fool COMBINED (SVD + MVEE)? -> {any_combined_fool}")
    print(f"DONE in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
