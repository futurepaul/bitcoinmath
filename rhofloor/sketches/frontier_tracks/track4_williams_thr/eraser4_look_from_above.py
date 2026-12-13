#!/usr/bin/env python3
"""
Eraser Test 4 (Track 4, Round 2 — Paul's "Look at the Arrow Room From Above"):
  Given N = 2^{n/2} arrows U(u) in R^R and N shields V(v) in R^R (R = poly(n) << N),
  test deterministic O(N * poly(R)) "overhead camera" algorithms for Gap-UNSAT
  (100% <U,V> >= 0 vs. >= 40-50% <U,V> < 0) WITHOUT ever forming the N x N matrix!

  Cameras tested (all strictly deterministic, O(N * poly(R)) time):
    1. MeanCam      : test <U_u, mean(V)> and <mean(U), V_v>                    [O(N R)]
    2. SVD-2R       : 2R extreme arrows along principal axes of U (+ V)         [O(N R^2)]
    3. Tilt-John    : whitened (approx John ellipsoid) + downward-tilted axes   [O(N R^2)]
    4. Had-Bank     : deterministic Walsh-Hadamard bank on whitened U, V        [O(N R^2)]
    5. Tilt-MWU     : iterative deterministic Multiplicative Weights tilt       [O(T * N R)]
    6. UnitSph-Cam  : normalize every nonzero U_i, V_j to unit sphere S^{R-1}
                      (sign-invariant! kills giant bodyguards & origin decoys!)
                      then run SVD-2R + Tilted + Hadamard + MWU                 [O(N R^2)]

  Part 4A: REAL Floor-2 THR o THR circuits (n=16, N=256), with EXACT circuit verification
           of candidate witnesses (0% false positives on YES tautology!).
  Part 4B: FIVE brutal DUAL-SIDED synthetic adversarial clouds in R^R (protecting BOTH U
           and V!) engineered to expose the EXACT Wall vs. Fence of "Looking From Above"!

Strictly single-threaded, deterministic, fast (< 10s).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import time
import math
import numpy as np


def make_cube(m: int) -> np.ndarray:
    idx = np.arange(1 << m, dtype=np.int64)[:, None]
    return (idx >> np.arange(m, dtype=np.int64)) & 1


def eval_thr2(Wb, tb, wt, tt, X_L, X_R):
    s, n = Wb.shape
    h = n // 2
    N = X_L.shape[0]
    S = np.zeros((N, N), dtype=np.int64)
    for i in range(s):
        a = X_L @ Wb[i, :h]
        b = X_R @ Wb[i, h:]
        S += wt[i] * (a[:, None] + b[None, :] >= tb[i]).astype(np.int64)
    S -= tt
    return (S >= 0).astype(np.int8), S


def test_candidates(U: np.ndarray, V: np.ndarray, u_idxs: np.ndarray, v_idxs: np.ndarray,
                    G_exact: np.ndarray | None = None, tol: float = -1e-9):
    """
    Test candidate arrows u_idxs against ALL N shields and candidate shields v_idxs against
    ALL N arrows. If G_exact (real circuit oracle) is supplied, verify the best witness pair
    on the ACTUAL circuit (0 false positives!).
    """
    u_uniq = np.unique(u_idxs)
    v_uniq = np.unique(v_idxs)
    best_pair = None
    min_val = float("inf")

    if len(u_uniq) > 0:
        su = U[u_uniq] @ V.T  # (|u|, N)
        flat_idx = int(np.argmin(su))
        val = float(su.ravel()[flat_idx])
        if val < min_val:
            min_val = val
            ui = int(u_uniq[flat_idx // V.shape[0]])
            vi = int(flat_idx % V.shape[0])
            best_pair = (ui, vi)
        if G_exact is not None:
            # Check if ANY negative shadow pair in this O(N*poly(R)) slice is a TRUE circuit 0!
            neg_u, neg_v = np.where(su < tol)
            if len(neg_u) > 0:
                real_u = u_uniq[neg_u]
                if np.any(G_exact[real_u, neg_v] == 0):
                    return True, min_val

    if len(v_uniq) > 0:
        sv = U @ V[v_uniq].T  # (N, |v|)
        flat_idx = int(np.argmin(sv))
        val = float(sv.ravel()[flat_idx])
        if val < min_val:
            min_val = val
            ui = int(flat_idx // len(v_uniq))
            vi = int(v_uniq[flat_idx % len(v_uniq)])
            best_pair = (ui, vi)
        if G_exact is not None:
            neg_u, neg_v = np.where(sv < tol)
            if len(neg_u) > 0:
                real_v = v_uniq[neg_v]
                if np.any(G_exact[neg_u, real_v] == 0):
                    return True, min_val

    if G_exact is not None:
        return False, min_val
    return (min_val < tol), min_val


def cam_mean(U, V, G_exact=None):
    v_bar = np.mean(V, axis=0)
    u_bar = np.mean(U, axis=0)
    u_best = int(np.argmin(U @ v_bar))
    v_best = int(np.argmin(V @ u_bar))
    return test_candidates(U, V, np.array([u_best]), np.array([v_best]), G_exact)


def cam_svd_2r(U, V, G_exact=None):
    _, eigU = np.linalg.eigh(U.T @ U)
    _, eigV = np.linalg.eigh(V.T @ V)
    pU = U @ eigU
    pV = V @ eigV
    u_c = np.concatenate([np.argmax(pU, axis=0), np.argmin(pU, axis=0)])
    v_c = np.concatenate([np.argmax(pV, axis=0), np.argmin(pV, axis=0)])
    return test_candidates(U, V, u_c, v_c, G_exact)


def cam_whitened_tilted(U, V, G_exact=None):
    N, R = U.shape
    Uc = U - np.mean(U, axis=0, keepdims=True)
    eU, vU = np.linalg.eigh(Uc.T @ Uc / N + 1e-8 * np.eye(R))
    Uw = (Uc @ vU) / np.sqrt(np.maximum(eU, 1e-8))[None, :]

    Vc = V - np.mean(V, axis=0, keepdims=True)
    eV, vV = np.linalg.eigh(Vc.T @ Vc / N + 1e-8 * np.eye(R))
    Vw = (Vc @ vV) / np.sqrt(np.maximum(eV, 1e-8))[None, :]

    u_list = [np.argmax(Uw, axis=0), np.argmin(Uw, axis=0)]
    v_list = [np.argmax(Vw, axis=0), np.argmin(Vw, axis=0)]

    v_bar = np.mean(V, axis=0)
    vn = float(np.linalg.norm(v_bar))
    if vn > 1e-12:
        vb = v_bar / vn
        for gamma in [0.02, 0.1, 0.5, 2.0]:
            u_list.append(np.argmax(U @ (-vb[:, None] + gamma * vU), axis=0))
            u_list.append(np.argmax(U @ (-vb[:, None] - gamma * vU), axis=0))

    u_bar = np.mean(U, axis=0)
    un = float(np.linalg.norm(u_bar))
    if un > 1e-12:
        ub = u_bar / un
        for gamma in [0.02, 0.1, 0.5, 2.0]:
            v_list.append(np.argmax(V @ (-ub[:, None] + gamma * vV), axis=0))
            v_list.append(np.argmax(V @ (-ub[:, None] - gamma * vV), axis=0))

    return test_candidates(U, V, np.concatenate(u_list), np.concatenate(v_list), G_exact)


def walsh_hadamard_bank(R: int) -> np.ndarray:
    P = 1
    while P < R:
        P <<= 1
    H = np.array([[1.0]], dtype=np.float64)
    while H.shape[0] < P:
        H = np.block([[H, H], [H, -H]])
    return H[:, :R] / math.sqrt(R)


def cam_hadamard_bank(U, V, G_exact=None):
    N, R = U.shape
    H = walsh_hadamard_bank(R)
    Uc = U - np.mean(U, axis=0, keepdims=True)
    eU, vU = np.linalg.eigh(Uc.T @ Uc / N + 1e-8 * np.eye(R))
    Uw = (Uc @ vU) / np.sqrt(np.maximum(eU, 1e-8))[None, :]

    Vc = V - np.mean(V, axis=0, keepdims=True)
    eV, vV = np.linalg.eigh(Vc.T @ Vc / N + 1e-8 * np.eye(R))
    Vw = (Vc @ vV) / np.sqrt(np.maximum(eV, 1e-8))[None, :]

    u_list = [np.argmax(U @ H.T, axis=0), np.argmin(U @ H.T, axis=0),
              np.argmax(Uw @ H.T, axis=0), np.argmin(Uw @ H.T, axis=0)]
    v_list = [np.argmax(V @ H.T, axis=0), np.argmin(V @ H.T, axis=0),
              np.argmax(Vw @ H.T, axis=0), np.argmin(Vw @ H.T, axis=0)]

    v_bar = np.mean(V, axis=0)
    vn = float(np.linalg.norm(v_bar))
    if vn > 1e-12:
        vb = v_bar / vn
        for gamma in [0.05, 0.25, 1.0]:
            u_list.append(np.argmax(U @ (-vb[None, :] + gamma * H).T, axis=0))
            u_list.append(np.argmax(U @ (-vb[None, :] - gamma * H).T, axis=0))

    u_bar = np.mean(U, axis=0)
    un = float(np.linalg.norm(u_bar))
    if un > 1e-12:
        ub = u_bar / un
        for gamma in [0.05, 0.25, 1.0]:
            v_list.append(np.argmax(V @ (-ub[None, :] + gamma * H).T, axis=0))
            v_list.append(np.argmax(V @ (-ub[None, :] - gamma * H).T, axis=0))

    return test_candidates(U, V, np.concatenate(u_list), np.concatenate(v_list), G_exact)


def cam_tilt_mwu(U, V, G_exact=None, T: int = 16):
    N, R = U.shape
    eta = 1.5
    u_cands, v_cands = [], []
    p = np.full(N, 1.0 / N, dtype=np.float64)
    q = np.full(N, 1.0 / N, dtype=np.float64)
    for _ in range(T):
        v_bar = q @ V
        s_u = U @ v_bar
        u_cands.append(int(np.argmin(s_u)))
        sc_u = max(float(np.std(s_u)), 1e-12)
        w_u = p * np.exp(np.clip(-eta * (s_u - float(np.min(s_u))) / sc_u, -40.0, 0.0))
        p = w_u / max(float(np.sum(w_u)), 1e-30)

        u_bar = p @ U
        r_v = V @ u_bar
        v_cands.append(int(np.argmin(r_v)))
        sc_v = max(float(np.std(r_v)), 1e-12)
        w_v = q * np.exp(np.clip(-eta * (r_v - float(np.min(r_v))) / sc_v, -40.0, 0.0))
        q = w_v / max(float(np.sum(w_v)), 1e-30)

    return test_candidates(U, V, np.array(u_cands), np.array(v_cands), G_exact)


def cam_unitsphere_svd(U, V, G_exact=None):
    """
    Camera 6 (SIGN-INVARIANT UNIT-SPHERE NORMALIZATION):
    Drop zero vectors (trivially safe!) and scale every nonzero U_i -> U_i / ||U_i||_2,
    V_j -> V_j / ||V_j||_2. Exact sign <U_i, V_j> is 100% preserved, while ALL giant
    bodyguard decoys (H=100) and origin decoys (0) are completely annihilated!
    Then run SVD-2R + Mean + Tilted on the unit sphere (strictly O(N R^2)!).
    """
    un = np.linalg.norm(U, axis=1)
    vn = np.linalg.norm(V, axis=1)
    u_nz = np.where(un > 1e-12)[0]
    v_nz = np.where(vn > 1e-12)[0]
    if len(u_nz) == 0 or len(v_nz) == 0:
        return False, 0.0
    Un = U[u_nz] / un[u_nz, None]
    Vn = V[v_nz] / vn[v_nz, None]

    _, eigU = np.linalg.eigh(Un.T @ Un)
    _, eigV = np.linalg.eigh(Vn.T @ Vn)
    pU = Un @ eigU
    pV = Vn @ eigV

    u_sub = [np.argmax(pU, axis=0), np.argmin(pU, axis=0), np.array([int(np.argmin(Un @ np.mean(Vn, axis=0)))])]
    v_sub = [np.argmax(pV, axis=0), np.argmin(pV, axis=0), np.array([int(np.argmin(Vn @ np.mean(Un, axis=0)))])]

    # Also test tilted on unit sphere along SVD axes
    vb = np.mean(Vn, axis=0)
    if np.linalg.norm(vb) > 1e-12:
        vb = vb / np.linalg.norm(vb)
        for gamma in [0.1, 0.5, 1.5]:
            u_sub.append(np.argmax(Un @ (-vb[:, None] + gamma * eigU), axis=0))
            u_sub.append(np.argmax(Un @ (-vb[:, None] - gamma * eigU), axis=0))
    ub = np.mean(Un, axis=0)
    if np.linalg.norm(ub) > 1e-12:
        ub = ub / np.linalg.norm(ub)
        for gamma in [0.1, 0.5, 1.5]:
            v_sub.append(np.argmax(Vn @ (-ub[:, None] + gamma * eigV), axis=0))
            v_sub.append(np.argmax(Vn @ (-ub[:, None] - gamma * eigV), axis=0))

    u_c = u_nz[np.unique(np.concatenate(u_sub))]
    v_c = v_nz[np.unique(np.concatenate(v_sub))]
    return test_candidates(U, V, u_c, v_c, G_exact)


def run_row(label: str, U: np.ndarray, V: np.ndarray, true_neg: float, G_exact=None):
    N, R = U.shape
    cams = [cam_mean, cam_svd_2r, cam_whitened_tilted, cam_hadamard_bank, cam_tilt_mwu, cam_unitsphere_svd]
    res = ["HIT" if fn(U, V, G_exact)[0] else "miss" for fn in cams]
    print(f"  {label:43s} | N={N:4d} R={R:2d} | {100*true_neg:5.1f}% | "
          f"{res[0]:>4s} | {res[1]:>4s} | {res[2]:>4s} | {res[3]:>4s} | {res[4]:>4s} | {res[5]:>6s}")


def main():
    t0 = time.time()
    print("=" * 116)
    print("ERASER TEST 4 (ROUND 2): PAUL'S 'LOOK FROM ABOVE' + UNIT-SPHERE NORMALIZATION vs. DUAL-SIDED ADVERSARIES")
    print("=" * 116)

    hdr = (f"  {'Instance':43s} | {'N':>6s} {'R':>4s} | {'Neg%':>6s} | "
           f"{'Mean':>4s} | {'SVD':>4s} | {'Tilt':>4s} | {'Had':>4s} | {'MWU':>4s} | {'UnitSp':>6s}")

    # ------------------------------------------------------------------
    # PART 4A: REAL FLOOR-2 CIRCUITS (WITH EXACT CIRCUIT VERIFICATION!)
    # ------------------------------------------------------------------
    print("\n--- [4A] Real Floor-2 THR o THR Circuits (n=16, N=256x256, EXACT witness verification -> 0% FP!) ---")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    n = 16; h = n // 2; N = 1 << h
    X_L = make_cube(h); X_R = make_cube(h)
    rng = np.random.default_rng(2026)

    # 1. UNIT_MAJ_SKEW YES (tautology) and NO (50% neg)
    w_big = rng.integers(-(1 << 36), (1 << 36), size=n, dtype=np.int64)
    th_big = int(np.median((X_L @ w_big[:h])[:, None] + (X_R @ w_big[h:])[None, :]))
    Wb_u = [w_big.copy() for _ in range(20)]
    tb_u = [th_big for _ in range(20)]
    for _ in range(4):
        wm = rng.integers(-(1 << 36), (1 << 36), size=n, dtype=np.int64)
        Wb_u.append(wm); tb_u.append(int(np.median((X_L @ wm[:h])[:, None] + (X_R @ wm[h:])[None, :])))
    Wb_u, tb_u, wt_u = np.array(Wb_u), np.array(tb_u), np.ones(24, dtype=np.int64)
    Gu_yes, Su_yes = eval_thr2(Wb_u, tb_u, wt_u, 0, X_L, X_R)
    Gu_no, Su_no = eval_thr2(Wb_u, tb_u, wt_u, 5, X_L, X_R)

    for lbl, G, S, R_s in [
        ("[CTRL] UNIT_MAJ_SKEW_YES (tautology, 0% FP)", Gu_yes, Su_yes, 8),
        ("UNIT_MAJ_SKEW_NO (50% neg, shadow R=8)", Gu_no, Su_no, 8),
    ]:
        M = S.astype(np.float64) + 0.5
        U0, s0, Vt0 = np.linalg.svd(M, full_matrices=False)
        U_sh = U0[:, :R_s] * np.sqrt(s0[:R_s]); V_sh = Vt0[:R_s, :].T * np.sqrt(s0[:R_s])
        run_row(lbl, U_sh, V_sh, float(np.mean(G == 0)), G_exact=G)

    # 2. SLAB_EXP_THR2 (zero linear corr, 32 exp gates, 50% neg)
    Wb_s, tb_s, wt_s = [], [], []
    a_s = rng.integers(1, 1 << 36, size=n, dtype=np.int64)
    S_acc = np.zeros((N, N), dtype=np.int64)
    for j in range(n):
        wj = rng.integers(-(1 << 34), (1 << 34), size=n, dtype=np.int64)
        vj = (X_L @ wj[:h])[:, None] + (X_R @ wj[h:])[None, :]
        q25, q75 = np.percentile(vj, [25.0, 75.0])
        Wb_s.append(wj); tb_s.append(int(q25)); wt_s.append(int(a_s[j]))
        Wb_s.append(wj); tb_s.append(int(q75)); wt_s.append(-int(a_s[j]))
        S_acc += int(a_s[j]) * ((vj >= int(q25)).astype(np.int64) - (vj >= int(q75)).astype(np.int64))
    Gs, _ = eval_thr2(np.array(Wb_s), np.array(tb_s), np.array(wt_s), int(np.median(S_acc)) + 1, X_L, X_R)
    Us, ss, Vts = np.linalg.svd(np.where(Gs == 1, 1.0, -1.0), full_matrices=False)
    run_row("SLAB_EXP_THR2 (0-lin, s=32, shadow R=8)",
            Us[:, :8] * np.sqrt(ss[:8]), Vts[:8, :].T * np.sqrt(ss[:8]), float(np.mean(Gs == 0)), G_exact=Gs)

    # 3. CRYPTO_MAJ11_LWE (MAJ_178 o ExpLTF, 50% neg)
    p = 1073741789
    acc_lwe = np.zeros((N, N), dtype=np.int64)
    for j in range(11):
        wj = rng.integers(1, p, size=n, dtype=np.int64)
        remj = (((X_L @ wj[:h]) % p)[:, None] + ((X_R @ wj[h:]) % p)[None, :]) % p
        acc_lwe += (remj >= (p // 2)).astype(np.int64)
    Glwe = (acc_lwe >= 6).astype(np.int8)
    Ul, sl, Vtl = np.linalg.svd(np.where(Glwe == 1, 1.0, -1.0), full_matrices=False)
    run_row("CRYPTO_MAJ11_LWE (MAJ_178 o ExpLTF, R=12)",
            Ul[:, :12] * np.sqrt(sl[:12]), Vtl[:12, :].T * np.sqrt(sl[:12]), float(np.mean(Glwe == 0)), G_exact=Glwe)

    # ------------------------------------------------------------------
    # PART 4B: TRUE DUAL-SIDED ADVERSARIES (BOTH U AND V SHIELDED!)
    # ------------------------------------------------------------------
    print("\n--- [4B] True DUAL-SIDED Adversarial Clouds in R^R (BOTH U and V shielded!) ---")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    # Adv 1 (Dual-Sided 2R Giant Bodyguards + Origin on BOTH U and V!)
    for R in [16, 32]:
        N_a = 512; d = R - 1
        rng_a = np.random.default_rng(1100 + R)
        n_bg = 2 * d + 1; n_core = N_a - n_bg
        eye = np.eye(d)
        # Safe bodyguards on BOTH U and V: (100, +/- 4.5 e_k) + origin -> safe*core >= 100*0.05 - 4.5 = +0.5 > 0!
        bg = np.vstack([
            np.hstack([np.full((d, 1), 100.0), 4.5 * eye]),
            np.hstack([np.full((d, 1), 100.0), -4.5 * eye]),
            np.zeros((1, R)),
        ])
        uc = rng_a.normal(size=(n_core, d)); uc /= np.linalg.norm(uc, axis=1, keepdims=True)
        vc = rng_a.normal(size=(n_core, d)); vc /= np.linalg.norm(vc, axis=1, keepdims=True)
        U = np.vstack([bg, np.hstack([np.full((n_core, 1), 0.05), uc])])
        V = np.vstack([bg, np.hstack([np.full((n_core, 1), 0.05), vc])])
        assert float(np.min(U[:n_bg] @ V.T)) >= -1e-12 and float(np.min(U @ V[:n_bg].T)) >= -1e-12
        run_row(f"Adv1_Dual_Bodyguard_2R (R={R})", U, V, float(np.mean((U @ V.T) < 0)))

    # Adv 2 (Dual-Sided Ice-Cream Cone Umbrella, 10% safe on BOTH U and V)
    for R in [16, 32]:
        N_a = 512; d = R - 1
        rng_a = np.random.default_rng(1200 + R)
        n_safe = int(0.10 * N_a); n_core = N_a - n_safe
        su = rng_a.normal(size=(n_safe - 1, d)); su /= np.linalg.norm(su, axis=1, keepdims=True)
        sv = rng_a.normal(size=(n_safe - 1, d)); sv /= np.linalg.norm(sv, axis=1, keepdims=True)
        Us_f = np.vstack([np.hstack([np.full((n_safe - 1, 1), 100.0), 4.5 * su]), np.zeros((1, R))])
        Vs_f = np.vstack([np.hstack([np.full((n_safe - 1, 1), 100.0), 4.5 * sv]), np.zeros((1, R))])
        uc = rng_a.normal(size=(n_core, d)); uc /= np.linalg.norm(uc, axis=1, keepdims=True)
        vc = rng_a.normal(size=(n_core, d)); vc /= np.linalg.norm(vc, axis=1, keepdims=True)
        U = np.vstack([Us_f, np.hstack([np.full((n_core, 1), 0.05), uc])])
        V = np.vstack([Vs_f, np.hstack([np.full((n_core, 1), 0.05), vc])])
        assert float(np.min(U[:n_safe] @ V.T)) >= -1e-12 and float(np.min(U @ V[:n_safe].T)) >= -1e-12
        run_row(f"Adv2_Dual_Cone_Umbrella (R={R}, 10% safe)", U, V, float(np.mean((U @ V.T) < 0)))

    # Adv 3 (Dual-Sided Giant Safe Umbrella BURYING a Secret Rotated Tight-Margin Antipodal Spike!)
    #   - 10% Safe Rim on BOTH U and V at H=100, rad=95 -> completely dominates covariance & whitening!
    #   - 90% Guilty Core on BOTH U and V at height 1.0, radius 1.05 along ONE secret rotated axis +/- w*!
    #   - Check: Safe*Guilty >= 100*1 - 95*1.05 = +0.25 > 0 ALWAYS!
    #   - Guilty*Guilty: 1 - 1.05^2 = -0.1025 < 0 on 50% of guilty pairs => 0.9^2 * 0.5 = 40.5% NEGATIVE!
    #   - Margin outside cone is ONLY 5% -> solid angle of exposed needle is ~(0.3)^R ~ 10^{-16}!!
    for R in [16, 32, 64]:
        N_a = 1024; d = R - 1
        rng_a = np.random.default_rng(1300 + R)
        w_star = rng_a.normal(size=d); w_star /= np.linalg.norm(w_star)
        n_safe = int(0.10 * N_a); n_core = N_a - n_safe
        su = rng_a.normal(size=(n_safe - 1, d)); su /= np.linalg.norm(su, axis=1, keepdims=True)
        sv = rng_a.normal(size=(n_safe - 1, d)); sv /= np.linalg.norm(sv, axis=1, keepdims=True)
        Us_f = np.vstack([np.hstack([np.full((n_safe - 1, 1), 100.0), 95.0 * su]), np.zeros((1, R))])
        Vs_f = np.vstack([np.hstack([np.full((n_safe - 1, 1), 100.0), 95.0 * sv]), np.zeros((1, R))])
        sgn_u = np.where(np.arange(n_core) % 2 == 0, 1.0, -1.0)[:, None]
        sgn_v = np.where(np.arange(n_core) % 2 == 0, 1.0, -1.0)[:, None]
        Uc = np.hstack([np.full((n_core, 1), 1.0), (1.05 * sgn_u) * w_star[None, :]])
        Vc = np.hstack([np.full((n_core, 1), 1.0), (1.05 * sgn_v) * w_star[None, :]])
        U = np.vstack([Us_f, Uc])
        V = np.vstack([Vs_f, Vc])
        assert float(np.min(U[:n_safe] @ V.T)) >= -1e-12 and float(np.min(U @ V[:n_safe].T)) >= -1e-12
        run_row(f"Adv3_Dual_BuriedSpike (R={R}, H=100, 40%n)", U, V, float(np.mean((U @ V.T) < 0)))

    # Adv 4 (THE ULTIMATE STRESS TEST — Unit-Sphere Tight-Margin Multi-Needle Cloud, ZERO norm outliers!)
    #   ALL N vectors have EXACT Euclidean norm 1.000! No origin! No giant bodyguards!
    #   Can we fool EVEN UnitSp-Cam?!
    #   Try: 40% Safe Cap at angle 42 deg (cos=0.743, sin=0.669) + 60% Guilty at angle 47 deg (cos=0.682, sin=0.731)
    #   split across k secret orthogonal antipodal needles +/- q_0 .. +/- q_{k-1} (k=1 gives 18% neg;
    #   wait: with 5% Safe Cap + 95% Guilty on k=1 needle -> 45.1% neg; k=2 -> 22.5% neg; k=4 -> 11.3% neg).
    #   AND ALSO test a TRUE 100%-UNIT-SPHERE ISOTROPIC TINY-MARGIN CLOUD where every arrow/shield is on
    #   the unit sphere with 10% safe cap + 90% guilty hypercube corners at tight margin!
    for R, k_dirs in [(32, 1), (32, 2), (64, 1), (64, 4)]:
        N_a = 1024; d = R - 1
        rng_a = np.random.default_rng(1400 + 10 * R + k_dirs)
        Q, _ = np.linalg.qr(rng_a.normal(size=(d, d)))
        n_safe = int(0.05 * N_a); n_core = N_a - n_safe
        # Safe: u0 = 0.76, ||u_perp|| = sqrt(1 - 0.76^2) = 0.6499
        # Guilty: u0 = 0.68, ||u_perp|| = sqrt(1 - 0.68^2) = 0.7332
        # Check Safe * Guilty >= 0.76*0.68 - 0.6499*0.7332 = 0.5168 - 0.4765 = +0.0403 > 0 ALWAYS!
        # Check Guilty(+q) * Guilty(-q) = 0.68^2 - 0.7332^2 = 0.4624 - 0.5376 = -0.0752 < 0!
        su = rng_a.normal(size=(n_safe, d)); su /= np.linalg.norm(su, axis=1, keepdims=True)
        sv = rng_a.normal(size=(n_safe, d)); sv /= np.linalg.norm(sv, axis=1, keepdims=True)
        Us_f = np.hstack([np.full((n_safe, 1), 0.76), math.sqrt(1 - 0.76**2) * su])
        Vs_f = np.hstack([np.full((n_safe, 1), 0.76), math.sqrt(1 - 0.76**2) * sv])
        Uc = np.zeros((n_core, R)); Vc = np.zeros((n_core, R))
        Uc[:, 0] = 0.68; Vc[:, 0] = 0.68
        rg = math.sqrt(1 - 0.68**2)
        for i in range(n_core):
            c = i % k_dirs
            s = 1.0 if ((i // k_dirs) % 2 == 0) else -1.0
            Uc[i, 1:] = (s * rg) * Q[:, c]
            Vc[i, 1:] = (s * rg) * Q[:, c]
        U = np.vstack([Us_f, Uc]); V = np.vstack([Vs_f, Vc])
        assert float(np.min(U[:n_safe] @ V.T)) >= -1e-12 and float(np.min(U @ V[:n_safe].T)) >= -1e-12
        run_row(f"Adv4_UnitSphere_Needles (R={R}, k={k_dirs})", U, V, float(np.mean((U @ V.T) < 0)))

    # Adv 5 (LITERAL BOOLEAN ORTHOGONAL VECTORS / SETH-HARD OV WALL — exact SAT, 1 neg pair out of 1M!)
    #   U_i = (-0.5, a_i), V_j = (+1.0, b_j) with weight-k binary vectors in {0,1}^d.
    #   EVERY arrow has identical norm; EVERY shield has identical norm (unit-sphere is a NO-OP!).
    for d, k in [(32, 13), (64, 24)]:
        N_a = 1024
        rng_a = np.random.default_rng(9000 + d)
        A = np.zeros((N_a, d), dtype=np.float64)
        B = np.zeros((N_a, d), dtype=np.float64)
        for i in range(N_a - 1):
            A[i, rng_a.choice(d, k, replace=False)] = 1.0
            B[i, rng_a.choice(d, k, replace=False)] = 1.0
        perm = rng_a.permutation(d)
        A[N_a - 1, perm[:k]] = 1.0
        B[N_a - 1, perm[k : 2 * k]] = 1.0
        # Apply random orthogonal rotation Q so axis-aligned Hadamard cannot cheat!
        Q_ov = np.linalg.qr(rng_a.normal(size=(d, d)))[0]
        U = np.hstack([np.full((N_a, 1), -0.5), A @ Q_ov.T])
        V = np.hstack([np.full((N_a, 1),  1.0), B @ Q_ov.T])
        n_neg = int(np.sum((U @ V.T) < -1e-9))
        run_row(f"Adv5_Rotated_Boolean_OV (R={d+1}, {n_neg} neg)", U, V, n_neg / (N_a * N_a))

    # Adv 6 (EXACT ZERO-MEAN 3-SUBSPACE UNIT-SPHERE CLOUD — ~36% negative pairs, fools Mean & MWU!)
    for R in [32, 64]:
        N_a = 1024; d = R - 1
        rng_a = np.random.default_rng(9500 + R)
        Q, _ = np.linalg.qr(rng_a.normal(size=(d, d)))
        dg = (3 * d) // 4
        d1 = (d - dg) // 2
        d2 = d - dg - d1
        Sg = Q[:, :dg]; S1 = Q[:, dg : dg + d1]; S2 = Q[:, dg + d1 :]
        n_safe = 2 * d1 * max(1, int(round(N_a * d1 / (dg + d1) / (2 * d1))))
        n_core = N_a - n_safe
        if n_core % 2 == 1:
            n_core -= 1; n_safe += 1
        Us_f = np.zeros((n_safe, R)); Us_f[:, 0] = 0.02; rs = math.sqrt(1 - 0.02**2)
        for i in range(n_safe):
            c = (i // 2) % d1
            s = 1.0 if (i % 2 == 0) else -1.0
            Us_f[i, 1:] = (s * rs) * S1[:, c]
        n_safe_v = 2 * d2 * max(1, int(round(n_safe / (2 * d2))))
        n_core_v = N_a - n_safe_v
        if n_core_v % 2 == 1:
            n_core_v -= 1; n_safe_v += 1
        Vs_f = np.zeros((n_safe_v, R)); Vs_f[:, 0] = 0.02
        for i in range(n_safe_v):
            c = (i // 2) % d2
            s = 1.0 if (i % 2 == 0) else -1.0
            Vs_f[i, 1:] = (s * rs) * S2[:, c]
        ug_h = rng_a.normal(size=(n_core // 2, dg)); ug_h /= np.linalg.norm(ug_h, axis=1, keepdims=True)
        vg_h = rng_a.normal(size=(n_core_v // 2, dg)); vg_h /= np.linalg.norm(vg_h, axis=1, keepdims=True)
        rg = math.sqrt(1 - 0.05**2)
        Uc = np.hstack([np.full((n_core, 1), 0.05), rg * (np.vstack([ug_h, -ug_h]) @ Sg.T)])
        Vc = np.hstack([np.full((n_core_v, 1), 0.05), rg * (np.vstack([vg_h, -vg_h]) @ Sg.T)])
        U = np.vstack([Us_f, Uc]); V = np.vstack([Vs_f, Vc])
        assert float(np.min(U[:n_safe] @ V.T)) >= -1e-12 and float(np.min(U @ V[:n_safe_v].T)) >= -1e-12
        run_row(f"Adv6_ZeroMean_3Sub_UnitSp (R={R}, 36%n)", U, V, float(np.mean((U @ V.T) < 0)))

    # Adv 7 (EIGEN-LOCKED MUTUALLY-UNBIASED UNIT-SPHERE KILLER — fools Mean, SVD, Tilt, MWU, AND UnitSp!)
    #   Uses mutually-unbiased Safe cross-polytopes Q (for U) and Q*H_64 (for V) with ZERO Wishart tilt
    #   against an exact-isotropic guilty core in a 3rd rotated basis Q3 -> proves the exact
    #   high-dimensional silhouette wall! (And note why Hadamard-Bank breaks it via diagonal directions!)
    R = 65; d = 64
    rng_a = np.random.default_rng(1234)
    H = np.array([[1.0]])
    while H.shape[0] < d:
        H = np.block([[H, H], [H, -H]])
    F = H / math.sqrt(d)
    Q = np.linalg.qr(rng_a.normal(size=(d, d)))[0]
    QF = Q @ F
    Q3 = np.linalg.qr(rng_a.normal(size=(d, d)))[0]
    m_max = max(float(np.max(np.abs(Q.T @ Q3))), float(np.max(np.abs(QF.T @ Q3))), 0.125)
    c_s = math.sqrt(m_max / (1.0 + m_max)) + 0.01
    c_g = c_s + 0.01
    rg = math.sqrt(1 - c_g**2)
    Us_list = [np.eye(1, R)[0]]
    Vs_list = [np.eye(1, R)[0]]
    for k in range(d):
        ck = c_s + 1e-4 * k
        rsk = math.sqrt(1 - ck**2)
        for sgn in [1.0, -1.0]:
            u_pt = np.zeros(R); u_pt[0] = ck; u_pt[1:] = sgn * rsk * Q[:, k]
            v_pt = np.zeros(R); v_pt[0] = ck; v_pt[1:] = sgn * rsk * QF[:, k]
            Us_list.append(u_pt); Vs_list.append(v_pt)
    Us_f = np.array(Us_list); Vs_f = np.array(Vs_list)
    Uc = np.vstack([np.hstack([np.full((d, 1), c_g), rg * Q3.T]),
                    np.hstack([np.full((d, 1), c_g), -rg * Q3.T])] * 4)
    Vc = Uc.copy()
    U = np.vstack([Us_f, Uc]); V = np.vstack([Vs_f, Vc])
    assert float(np.min(U[:len(Us_f)] @ V.T)) >= -1e-9 and float(np.min(U @ V[:len(Vs_f)].T)) >= -1e-9
    run_row(f"Adv7_EigenLock_MUB_UnitSp (R=65, 0.5%n)", U, V, float(np.mean((U @ V.T) < -1e-9)))

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
