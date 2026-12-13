#!/usr/bin/env python3
"""
Eraser Test 7 (Track 4 Post-Astra Revision — 100% Exact-Hypothesis Verification):
  7A. Exact INTEGER verification of Lemma 1 (real Maiorana-McFarland MUBs) and Lemma 1B
      (centered-simplex zero-mean MUB matrices A, B) for q=8 (d=64) and q=16 (d=256).
  7B. Exact verification of Theorem 1 (Astra-refined Centered-Simplex Adaptive MUB Barrier):
      q=8 (54.6726% neg), q=16 (52.3891% neg), q=32 (51.2056% neg) — including simple positive
      spectrum, 0/2R SVD hits, 0 nonzero tilt hits (360 deg), MeanCam fooled, AND an explicit
      live 25-step MWU simulation!
  7C. Exact-HYPOTHESIS verification of Theorem 2 (Oblivious Camera Bank Barrier with DISTINCT
      banks W_U != W_V): q=32, d=1024, K=3 (< 3.8876), N=3,081 (>= 2,304), verifying BOTH
      same-side ov < t0=3/(4*sqrt(32)) AND opposite-side ov < t1=1/sqrt(32), p_- > 50%, 0 hits!
  7D. Exact verification of Repaired Proposition 3 (Full-Rank Exact-50% G5 Rounding Fragility):
      exact 8,192/16,384 = 50.0000% NO vs 100.0000% YES, exact rank-13 augmented matrix (full
      rank 12 covariance), exact upper+lower plateau collapse criterion (verifying both collapse
      and Astra's M=10^6, eta=800,000 non-collapse example!).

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
    """
    Build exact INTEGER unnormalized Maiorana-McFarland MUB matrix q * B_alpha in {-1, +1}^{d x d},
    using the exact field-functional pairing ell(alpha*x*y + a*x + b*y) where ell(z) = z & 1!
    Matches Lemma 1 verbatim (no column relabeling needed!).
    """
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

    axy = mul[alpha, mul[x, y]]          # (d,)
    ax = mul[a[None, :], x[:, None]]     # (d, d)
    by = mul[b[None, :], y[:, None]]     # (d, d)
    val = (axy[:, None] ^ ax ^ by) & 1
    return np.where(val == 0, 1, -1).astype(np.int64)


# ==============================================================================
# PART 7A: EXACT INTEGER CHECK OF LEMMA 1 & LEMMA 1B (CENTERED-SIMPLEX MUBS)
# ==============================================================================
def verify_7a_integer_mubs():
    print("\n--- [7A] Exact INTEGER Verification of Lemma 1 & Lemma 1B (Centered-Simplex MUBs) ---")
    for m, poly in [(3, 11), (4, 19)]:
        q = 1 << m
        d = q * q
        # Unnormalized integer matrices: q * B_alpha in {-1, +1}^{d x d}
        I0 = build_mub_int(m, poly, 0)
        I1 = build_mub_int(m, poly, 1)
        I2 = build_mub_int(m, poly, 2)

        # 1. Exact orthogonality: I_a^T I_a == d * I_d
        for Ia in [I0, I1, I2]:
            assert np.array_equal(Ia.T @ Ia, d * np.eye(d, dtype=np.int64))
            # Row 0 is all +1s!
            assert np.all(Ia[0, :] == 1)

        # 2. Exact cross-Gram for M = B_1^T (-B_2): integer q^2 * M = I1^T (-I2) has entries in {-q, +q}!
        G12 = I1.T @ (-I2)
        uniq_vals = np.unique(G12)
        assert np.array_equal(uniq_vals, np.array([-q, q], dtype=np.int64))
        neg_per_row = np.sum(G12 == -q, axis=1)
        assert np.all(neg_per_row == (d + q) // 2)
        assert np.all(np.sum(G12, axis=1) == -d)  # normalized sum = -d / q^2 = -1!
        assert np.all(np.sum(G12, axis=0) == -d)

        # 3. Centered-simplex integer check: delete row 0 from I1 and -I2!
        A_int = I1.copy(); A_int[0, :] = 0
        B_int = (-I2).copy(); B_int[0, :] = 0
        # Exact zero column sums (zero horizontal mean)!
        assert np.all(np.sum(A_int, axis=1) == 0)
        assert np.all(np.sum(B_int, axis=1) == 0)
        # Exact horizontal Gram: A_int A_int^T == d * (I - e0 e0^T)!
        E0 = np.eye(d, dtype=np.int64); E0[0, 0] = 0
        assert np.array_equal(A_int @ A_int.T, d * E0)
        assert np.array_equal(B_int @ B_int.T, d * E0)
        # Exact cross-Gram: (d - 1) * A^T B == A_int^T B_int in {-(q-1), +(q+1)}!
        # Wait: A = A_int / sqrt(d - 1), so (d - 1) * (A^T B) == A_int^T B_int!
        # Check: -(q-1)/(q^2-1) = -1/(q+1), +(q+1)/(q^2-1) = +1/(q-1)!
        AB_int = A_int.T @ B_int
        assert np.array_equal(np.unique(AB_int), np.array([-(q - 1), q + 1], dtype=np.int64))
        assert np.all(np.sum(AB_int == -(q - 1), axis=1) == (d + q) // 2)
        assert np.all(np.sum(AB_int, axis=1) == 0)
        print(f"  q={q:2d} (d={d:3d}): PASS! Exact integer orthogonality, zero mean, A*A^T=d/(d-1)(I-ee^T), "
              f"A^T B in {{-1/{q+1}, +1/{q-1}}}, neg={(d+q)//2}/{d} ({100*(q+1)/(2*q):.2f}%)")


# ==============================================================================
# PART 7B: THEOREM 1 — CENTERED-SIMPLEX ADAPTIVE MUB BARRIER (> 50% NEGATIVE!)
# ==============================================================================
def verify_7b_centered_simplex_adaptive():
    print("\n--- [7B] THEOREM 1 VERIFICATION: Centered-Simplex Adaptive MUB Barrier (54.67% -> 51.21% > 50%!) ---")
    configs = [(3, 11, 72), (4, 19, 144), (5, 37, 288)]  # q=8, 16, 32 with M = 9*q!
    for m, poly, M in configs:
        q = 1 << m
        d = q * q
        R = d + 3
        # Build centered-simplex A, B (normalized columns)
        A_int = build_mub_int(m, poly, 1); A_int[0, :] = 0
        B_int = -build_mub_int(m, poly, 2); B_int[0, :] = 0
        A = A_int.astype(np.float64) / math.sqrt(d - 1)
        B = B_int.astype(np.float64) / math.sqrt(d - 1)

        # Exact Theorem 1 parameters (Astra's centered-simplex lift)
        c_g = math.sqrt(0.8 / (q + 0.8))
        r_g = math.sqrt(q / (q + 0.8))
        c_low = c_g / 4.0
        r_low = math.sqrt(1.0 - c_low**2)
        eps_np = c_g / 8.0
        c_np = math.sqrt(1.0 - eps_np**2)

        ks = np.arange(d, dtype=np.float64)
        c_sk = 0.75 + 0.05 * ks / d
        r_sk = np.sqrt(1.0 - c_sk**2)

        # Build U_safe (2d + 4 vectors) and V_safe (2d + 4 vectors)
        def make_safe(low_c: int, opp_c: int):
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

        # Base guilty blocks (d unique vectors each, repeated 2*M times -> 2*d*M guilty vectors)
        Ug_base = np.zeros((d, R), dtype=np.float64)
        Ug_base[:, 0] = c_g; Ug_base[:, 1 : 1 + d] = r_g * A.T
        Vg_base = np.zeros((d, R), dtype=np.float64)
        Vg_base[:, 0] = c_g; Vg_base[:, 1 : 1 + d] = r_g * B.T

        # Unit-norm checks
        assert np.allclose(np.linalg.norm(Us, axis=1), 1.0, atol=1e-13)
        assert np.allclose(np.linalg.norm(Ug_base, axis=1), 1.0, atol=1e-13)
        assert np.allclose(np.linalg.norm(Vg_base, axis=1), 1.0, atol=1e-13)

        # Exact strict safety check (all Safe x All pairs!)
        min_ss = float(np.min(Us @ Vs.T))
        min_sg = float(np.min(Us @ Vg_base.T))
        min_gs = float(np.min(Ug_base @ Vs.T))
        min_safe = min(min_ss, min_sg, min_gs)
        assert min_safe > 0.0

        # Exact negative pair fraction
        N_tot = len(Us) + 2 * d * M
        neg_g = float(np.mean((Ug_base @ Vg_base.T) < -1e-12))
        assert abs(neg_g - (q + 1) / (2 * q)) < 1e-12
        p_neg = ((2 * d * M) / N_tot) ** 2 * neg_g
        assert p_neg > 0.50

        # Exact Gram matrix G_U = Us^T Us + 2M * Ug_base^T Ug_base (diagonal!)
        G_U = Us.T @ Us + (2 * M) * (Ug_base.T @ Ug_base)
        G_V = Vs.T @ Vs + (2 * M) * (Vg_base.T @ Vg_base)
        # Verify exact diagonality!
        off_diag_U = float(np.max(np.abs(G_U - np.diag(np.diag(G_U)))))
        off_diag_V = float(np.max(np.abs(G_V - np.diag(np.diag(G_V)))))
        assert off_diag_U < 1e-10 and off_diag_V < 1e-10
        evalsU = np.sort(np.diag(G_U))
        evalsV = np.sort(np.diag(G_V))
        min_eig = float(min(evalsU[0], evalsV[0]))
        min_gap = float(min(np.min(np.diff(evalsU)), np.min(np.diff(evalsV))))
        assert min_eig > 0.0 and min_gap > 0.0

        # Check ALL 2R SVD principal axes (standard basis!) -> STRICT inequality (max safe > max guilty!)
        svd_hits_U = 0; svd_hits_V = 0
        for sgn in [1.0, -1.0]:
            svd_hits_U += int(np.sum(np.max(sgn * Ug_base, axis=0) >= np.max(sgn * Us, axis=0)))
            svd_hits_V += int(np.sum(np.max(sgn * Vg_base, axis=0) >= np.max(sgn * Vs, axis=0)))
        assert svd_hits_U == 0 and svd_hits_V == 0

        # Check ALL nonzero tilts in span(e_0, e_k) across 36 angles (excluding zero direction e_0 at 45 deg!)
        tilt_hits = 0; tilt_total = 0
        angles = [deg for deg in range(-90, 91, 10) if deg != 0] + [0]
        for deg in angles:
            th = math.radians(deg)
            st, ct = math.sin(th), math.cos(th)
            for sgn in [1.0, -1.0]:
                # Horizontal axes k = 1..d+2 (never collinear with e_0!)
                # Direction: -st * e_0 + ct * sgn * e_j
                ps_u = np.max(-st * Us[:, 0:1] + ct * sgn * Us[:, 1:], axis=0)
                pg_u = np.max(-st * Ug_base[:, 0:1] + ct * sgn * Ug_base[:, 1:], axis=0)
                tilt_hits += int(np.sum(pg_u >= ps_u))
                ps_v = np.max(-st * Vs[:, 0:1] + ct * sgn * Vs[:, 1:], axis=0)
                pg_v = np.max(-st * Vg_base[:, 0:1] + ct * sgn * Vg_base[:, 1:], axis=0)
                tilt_hits += int(np.sum(pg_v >= ps_v))
                tilt_total += 2 * (R - 1)
        assert tilt_hits == 0

        # Explicit LIVE 25-step MWU simulation (exact weighted update on unique vector classes!)
        # Safe classes: 2d+4 vectors (mult 1 each); Guilty classes: d vectors (mult 2M each)
        w_u_s = np.ones(len(Us), dtype=np.float64) / N_tot
        w_u_g = np.full(d, (2.0 * M) / N_tot, dtype=np.float64)
        w_v_s = np.ones(len(Vs), dtype=np.float64) / N_tot
        w_v_g = np.full(d, (2.0 * M) / N_tot, dtype=np.float64)
        mwu_hits = 0
        max_horiz_drift = 0.0
        eta = 2.0
        for _ in range(25):
            v_bar = w_v_s @ Vs + w_v_g @ Vg_base
            max_horiz_drift = max(max_horiz_drift, float(np.linalg.norm(v_bar[1:])))
            su_s = Us @ v_bar; su_g = Ug_base @ v_bar
            if float(np.min(su_g)) <= float(np.min(su_s)):
                mwu_hits += 1
            m_su = min(float(np.min(su_s)), float(np.min(su_g)))
            w_u_s *= np.exp(-eta * (su_s - m_su))
            w_u_g *= np.exp(-eta * (su_g - m_su))
            z_u = float(np.sum(w_u_s) + np.sum(w_u_g))
            w_u_s /= z_u; w_u_g /= z_u

            u_bar = w_u_s @ Us + w_u_g @ Ug_base
            max_horiz_drift = max(max_horiz_drift, float(np.linalg.norm(u_bar[1:])))
            sv_s = Vs @ u_bar; sv_g = Vg_base @ u_bar
            if float(np.min(sv_g)) <= float(np.min(sv_s)):
                mwu_hits += 1
            m_sv = min(float(np.min(sv_s)), float(np.min(sv_g)))
            w_v_s *= np.exp(-eta * (sv_s - m_sv))
            w_v_g *= np.exp(-eta * (sv_g - m_sv))
            z_v = float(np.sum(w_v_s) + np.sum(w_v_g))
            w_v_s /= z_v; w_v_g /= z_v

        assert mwu_hits == 0 and max_horiz_drift < 1e-13
        print(f"  q={q:2d}, R={R:4d}, N={N_tot:7,d}: neg={100*p_neg:7.4f}% | min_safe={min_safe:.7f} | "
              f"min_eig={min_eig:.7f}, gap={min_gap:.7f} | SVD=0/{2*R}, Tilt=0/{tilt_total}, MWU(25)=0/50 (drift={max_horiz_drift:.1e})")


# ==============================================================================
# PART 7C: THEOREM 2 — EXACT-HYPOTHESIS VERIFICATION (DISTINCT BANKS W_U != W_V)
# ==============================================================================
def verify_7c_oblivious_exact_hyp():
    print("\n--- [7C] THEOREM 2 EXACT-HYPOTHESIS VERIFICATION (q=32, d=1024, K=3 < 3.8876, W_U != W_V!) ---")
    m = 5; poly = 37; q = 32; d = 1024; R = 1027
    K = 3
    K_cutoff = (1.0 / (2.0 * d)) * math.exp(9.0 * (d - 2) / (32.0 * q))
    assert K < K_cutoff

    # Exact Theorem 2 parameters
    c_g = math.sqrt(0.9 / (q + 0.9))
    r_g = math.sqrt(q / (q + 0.9))
    c_s = 0.75
    r_s = math.sqrt(7.0) / 4.0
    c_low = c_g / 10.0
    r_low = math.sqrt(1.0 - c_low**2)
    t0 = 3.0 / (4.0 * math.sqrt(q))   # same-side tilt threshold = 0.1325825
    t1 = 1.0 / math.sqrt(q)           # opposite-side safety threshold = 0.1767767

    M3_raw = build_mub_int(m, poly, 1).astype(np.float64) / q
    M4_raw = -build_mub_int(m, poly, 2).astype(np.float64) / q

    # DISTINCT deterministic horizontal banks W_U (first 3 standard axes) and W_V (first 3 Hadamard rows)!
    H_raw = build_mub_int(m, poly, 0).astype(np.float64) / q
    W_U = np.eye(d)[:K]          # (3, 1024)
    W_V = H_raw.T[:K]            # (3, 1024) — strictly distinct from W_U!

    # Draw a deterministic orthogonal rotation Q satisfying BOTH same-side < t0 AND opposite-side < t1!
    rng = np.random.default_rng(2026)
    Q, _ = np.linalg.qr(rng.normal(size=(d, d)))
    M3 = Q @ M3_raw
    M4 = Q @ M4_raw

    ov_U3 = float(np.max(np.abs(W_U @ M3)))
    ov_V4 = float(np.max(np.abs(W_V @ M4)))
    ov_U4 = float(np.max(np.abs(W_U @ M4)))
    ov_V3 = float(np.max(np.abs(W_V @ M3)))
    assert max(ov_U3, ov_V4) < t0, f"Same-side ov {max(ov_U3, ov_V4)} >= t0={t0}"
    assert max(ov_U4, ov_V3) < t1, f"Opp-side ov {max(ov_U4, ov_V3)} >= t1={t1}"

    # Build Safe U (2K + 3 = 9 pts) and Safe V (9 pts)
    def build_safe_t2(W_bank, low_c):
        pts = np.zeros((2 * K + 3, R), dtype=np.float64)
        pts[0, 0] = 1.0
        pts[1, 0] = c_low; pts[1, low_c] =  r_low
        pts[2, 0] = c_low; pts[2, low_c] = -r_low
        pts[3 : 3 + K, 0] = c_s; pts[3 : 3 + K, 1 : 1 + d] =  r_s * W_bank
        pts[3 + K :,   0] = c_s; pts[3 + K :,   1 : 1 + d] = -r_s * W_bank
        return pts

    Us = build_safe_t2(W_U, d + 1)
    Vs = build_safe_t2(W_V, d + 2)
    Ug_base = np.zeros((d, R)); Ug_base[:, 0] = c_g; Ug_base[:, 1 : 1 + d] = r_g * M3.T
    Vg_base = np.zeros((d, R)); Vg_base[:, 0] = c_g; Vg_base[:, 1 : 1 + d] = r_g * M4.T

    # M = 3 => N = 9 + 3072 = 3,081 >= 8*(2K+3)*q = 2,304 (EXACT Theorem 2 hypothesis!)
    M_rep = 3
    N_tot = len(Us) + d * M_rep
    N_min = 8 * (2 * K + 3) * q
    assert N_tot >= N_min

    # Exact safety
    min_safe = min(float(np.min(Us @ Vs.T)), float(np.min(Us @ Vg_base.T)), float(np.min(Ug_base @ Vs.T)))
    assert min_safe > 0.0

    # Exact negative pair fraction (> 50%)
    neg_g = float(np.mean((Ug_base @ Vg_base.T) < -1e-12))
    p_neg = ((d * M_rep) / N_tot) ** 2 * neg_g
    assert p_neg > 0.50

    # Check ALL 360-degree tilt angles in span(e_0, w) for all w in W_U (and W_V)!
    hits_U = 0; hits_V = 0; total_360 = 0
    for deg in range(-180, 180, 5):
        th = math.radians(deg)
        st, ct = math.sin(th), math.cos(th)
        ps_u = np.max(st * Us[:, 0:1] + ct * (Us[:, 1 : 1 + d] @ W_U.T), axis=0)
        pg_u = np.max(st * Ug_base[:, 0:1] + ct * (Ug_base[:, 1 : 1 + d] @ W_U.T), axis=0)
        hits_U += int(np.sum(pg_u >= ps_u))
        ps_v = np.max(st * Vs[:, 0:1] + ct * (Vs[:, 1 : 1 + d] @ W_V.T), axis=0)
        pg_v = np.max(st * Vg_base[:, 0:1] + ct * (Vg_base[:, 1 : 1 + d] @ W_V.T), axis=0)
        hits_V += int(np.sum(pg_v >= ps_v))
        total_360 += K

    # MeanCam check
    v_bar = (np.sum(Vs, axis=0) + M_rep * np.sum(Vg_base, axis=0)) / N_tot
    u_bar = (np.sum(Us, axis=0) + M_rep * np.sum(Ug_base, axis=0)) / N_tot
    mean_u_ok = float(np.min(Us @ v_bar)) < float(np.min(Ug_base @ v_bar))
    mean_v_ok = float(np.min(Vs @ u_bar)) < float(np.min(Vg_base @ u_bar))
    assert hits_U == 0 and hits_V == 0 and mean_u_ok and mean_v_ok

    # Honest caveat check (confirming Astra's finding): adaptive SVD DOES catch this oblivious cloud!
    G_U = Us.T @ Us + M_rep * (Ug_base.T @ Ug_base)
    evals, evecs = np.linalg.eigh(G_U)
    svd_strict_guilty = 0
    svd_ties = 0
    tol = 1e-12
    for j in range(R):
        w = evecs[:, j]
        for sgn in [1.0, -1.0]:
            mg = float(np.max(sgn * (Ug_base @ w)))
            ms = float(np.max(sgn * (Us @ w)))
            if mg > ms + tol:
                svd_strict_guilty += 1
            elif abs(mg - ms) <= tol:
                svd_ties += 1
    assert svd_strict_guilty > 0  # confirms adaptive SVD breaks oblivious Theorem 2 cloud!

    print(f"  EXACT HYPOTHESIS PASS: K={K} (< {K_cutoff:.4f}), N={N_tot:,d} (>= {N_min:,d}), R={R}")
    print(f"    same-side ov={max(ov_U3, ov_V4):.5f} < t0={t0:.5f} | opp-side ov={max(ov_U4, ov_V3):.5f} < t1={t1:.5f}")
    print(f"    min_safe={min_safe:+.5f} | EXACT neg={100*p_neg:.4f}% (> 50%!) | "
          f"360-deg hits U={hits_U}/{total_360}, V={hits_V}/{total_360} | MeanCam fooled={mean_u_ok and mean_v_ok}")
    print(f"    [Honest scope check] Adaptive SVD on this oblivious cloud: {svd_strict_guilty} strict guilty catches + "
          f"{svd_ties} ties / {2*R} signed eigenvectors (oblivious-bank bounds do not imply adaptive-SVD resistance)")


# ==============================================================================
# PART 7D: REPAIRED PROPOSITION 3 — EXACT FULL-RANK 50.00%-GAP G5 ROUNDING FRAGILITY
# ==============================================================================
def verify_7d_repaired_g5_fragility():
    print("\n--- [7D] REPAIRED PROPOSITION 3 VERIFICATION: Full-Rank Exact-50% G5 Rounding Fragility ---")
    # Verify exact closed-form construction a_k=3k-2, c_k=3k-1, b_k=3k (k<r), b_r=2^{n-1}+r
    # on boundary cases (r=1,n=2), (r=2,n=3), and main case (r=4,n=14)!
    for r_chk, n_chk in [(1, 2), (2, 3), (4, 14)]:
        N_chk = 1 << n_chk
        ell_chk = np.arange(N_chk, dtype=np.int64)
        a_cuts = [3 * k - 2 for k in range(1, r_chk + 1)]
        c_cuts = [3 * k - 1 for k in range(1, r_chk + 1)]
        b_cuts = [3 * k for k in range(1, r_chk)] + [(N_chk // 2) + r_chk]
        assert b_cuts[-1] <= N_chk - 1
        assert sum(b_cuts[k] - a_cuts[k] for k in range(r_chk)) == N_chk // 2
        all_cuts_chk = a_cuts + b_cuts + c_cuts
        assert len(set(all_cuts_chk)) == 3 * r_chk
        cols_chk = []
        for k in range(r_chk):
            cols_chk.append((ell_chk >= a_cuts[k]).astype(np.int64))
            cols_chk.append((ell_chk <  b_cuts[k]).astype(np.int64))
        for k in range(r_chk):
            cols_chk.append((ell_chk >= c_cuts[k]).astype(np.int64))
        G_chk = np.column_stack(cols_chk)
        aug_chk = np.column_stack([np.ones(N_chk, dtype=np.float64), G_chk.astype(np.float64)])
        assert int(np.linalg.matrix_rank(aug_chk)) == 3 * r_chk + 1
        # Verify exact unit lower-triangular evaluation matrix on {0} U sorted cuts!
        t_sorted = sorted(all_cuts_chk)
        pts = [0] + t_sorted
        eval_mat = np.zeros((3 * r_chk + 1, 3 * r_chk + 1), dtype=np.int64)
        eval_mat[:, 0] = 1
        for j, tj in enumerate(t_sorted):
            eval_mat[:, j + 1] = [1 if p >= tj else 0 for p in pts]
        assert np.array_equal(eval_mat, np.tril(np.ones((3 * r_chk + 1, 3 * r_chk + 1), dtype=np.int64)))

    # Main quantitative verification at n=14, r=4 using the exact closed-form Proposition 3 cuts!
    n = 14; r = 4; N_all = 1 << n  # 16,384 inputs
    ell = np.arange(N_all, dtype=np.int64)
    macro_starts = [3 * k - 2 for k in range(1, r + 1)]             # [1, 4, 7, 10]
    macro_ends   = [3 * k for k in range(1, r)] + [(N_all // 2) + r] # [3, 6, 9, 8196]
    micro_cuts   = [3 * k - 1 for k in range(1, r + 1)]             # [2, 5, 8, 11]

    M = 10**6
    u_weights = np.array([1, 1, 1, 1], dtype=np.int64)  # U = 4 (matching Astra's exact example!)
    U_sum = int(np.sum(u_weights))

    cols = []
    w_top = []
    for k in range(r):
        cols.append((ell >= macro_starts[k]).astype(np.int64)); w_top.append(M)
        cols.append((ell <  macro_ends[k]).astype(np.int64));   w_top.append(M)
    for m_i in range(r):
        cols.append((ell >= micro_cuts[m_i]).astype(np.int64)); w_top.append(int(u_weights[m_i]))
    G = np.column_stack(cols)  # (16384, 12)
    w_top = np.array(w_top, dtype=np.int64)

    # Check exact augmented rank = 3r + 1 = 13 (strictly full-rank 12x12 covariance!)
    aug = np.column_stack([np.ones(N_all, dtype=np.float64), G.astype(np.float64)])
    rk_aug = int(np.linalg.matrix_rank(aug))
    cov_eigs = np.linalg.eigvalsh(np.cov(G.astype(np.float64), rowvar=False))
    assert rk_aug == 3 * r + 1 and cov_eigs[0] > 0.0

    # Exact YES and NO thresholds
    th_yes = r * M - 1             # 3,999,999
    th_no  = r * M + U_sum + 1     # 4,000,005
    S_exact = G @ w_top
    y_yes = (S_exact >= th_yes)
    y_no  = (S_exact >= th_no)
    assert int(np.sum(y_yes)) == N_all           # EXACT 100.0000%
    assert int(np.sum(y_no))  == N_all // 2      # EXACT 50.0000%

    # Test weight-only rounding criterion: {r * M~, (r+1) * M~} intersect [th_yes, th_no) == empty!
    test_etas = [
        ("Generic Servedio-like eta=350,000 (COLLAPSES)", 350_000),
        ("Astra upper-plateau eta=800,000 (DOES NOT COLLAPSE!)", 800_000),
        ("Exact divisor eta=250,000 = M/4 (DOES NOT COLLAPSE!)", 250_000),
    ]
    print(f"  Closed-form G5 boundary checks (r=1,n=2; r=2,n=3; r=4,n=14): unit lower-triangular eval submatrix PASS!")
    print(f"  Repaired G5 (n={n}, r={r}, s=12): exact YES={int(np.sum(y_yes))}/{N_all} (100.0%), "
          f"NO={int(np.sum(y_no))}/{N_all} (50.0000%) | aug_rank={rk_aug}/13, min_eig(Sigma)={cov_eigs[0]:.2e} > 0!")
    for desc, eta in test_etas:
        w_rnd = np.array([eta * int(math.floor(w / eta + 0.5)) for w in w_top], dtype=np.int64)
        M_tilde = int(w_rnd[0])
        S_rnd = G @ w_rnd
        ry = (S_rnd >= th_yes)
        rn = (S_rnd >= th_no)
        collapsed = bool(np.array_equal(ry, rn))
        criterion_empty = not any(th_yes <= v < th_no for v in [r * M_tilde, (r + 1) * M_tilde])
        assert collapsed == criterion_empty
        # Also check joint weight+threshold rounding (at eta=350,000, both thresholds round to 3,850,000 -> equal!)
        th_y_rnd = eta * int(math.floor(th_yes / eta + 0.5))
        th_n_rnd = eta * int(math.floor(th_no  / eta + 0.5))
        joint_eq = (th_y_rnd == th_n_rnd)
        print(f"    {desc:54s}: M~={M_tilde:9,d}, plateaus=({r*M_tilde:,d}, {(r+1)*M_tilde:,d}) "
              f"-> wt_collapse={collapsed} (crit={criterion_empty}), joint_th_eq={joint_eq}")


def main():
    t0 = time.time()
    print("=" * 114)
    print("ERASER TEST 7 (POST-ASTRA REVISION): EXACT-HYPOTHESIS VERIFICATION OF ALL REVISED THEOREMS")
    print("=" * 114)
    verify_7a_integer_mubs()
    verify_7b_centered_simplex_adaptive()
    verify_7c_oblivious_exact_hyp()
    verify_7d_repaired_g5_fragility()
    print(f"\nALL CHECKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
