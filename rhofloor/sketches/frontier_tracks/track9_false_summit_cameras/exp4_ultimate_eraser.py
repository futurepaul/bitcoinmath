"""
Track 9 Exploration 4:
TEST 1: Does the Two-Crown construction at d=144 or d=256 ALREADY break ALL of Track 9's exact Fence:
        - Origin-MVEE + Affine-MVEE
        - ALL uncentered SVD axes
        - ALL real mean tilts w = +-e + lam * mu_hat (ALL lam in R!)
        - ALL 1-step contact tilts w = +-e + lam * c for ALL c in C_orig U C_aff, lam in {-1, 0, 1}!
TEST 2: Can adding per-contact decoy guards B_{j,i}^+- ALSO break ALL REAL CONTINUUM 1-step contact tilts
        w = +-e + lam * c for ALL lam in R AND ALL c in C_orig U C_aff?!
TEST 3: What happens to Paul's 2-step / iterative false-summit ridge-climbing camera on BOTH constructions?!
"""
import numpy as np
from math import sqrt

def walsh_row(d, j):
    s = sqrt(d)
    return np.array([(-1)**((i & j).bit_count()) / s for i in range(d)])

def check_all_real_tilts_fast(be, bv, ge, gv):
    for i in range(len(ge)):
        slope = gv[i] - bv
        rhs = be - ge[i]
        zero_mask = np.abs(slope) < 1e-12
        if np.any(zero_mask & (rhs > 1e-12)):
            continue
        pos = slope >= 1e-12
        neg = slope <= -1e-12
        lo = np.max(rhs[pos] / slope[pos]) if np.any(pos) else -1e18
        hi = np.min(rhs[neg] / slope[neg]) if np.any(neg) else 1e18
        if lo <= hi + 1e-11:
            return True, lo, hi
    return False, None, None

def exact_origin_mvee_two_crown(S_aff, d, c_s, c_hi):
    """
    Analytical Origin-MVEE of S_aff = S_base U {T_+, T_-} in R^{d+2}!
    By symmetry, H is diagonal on z (H_{1,1} = a_z), and on (e_0, R^d) has exact basis form!
    Wait: S_base has d+1 points in R^{d+1} (z=0), T_+ and T_- have (c_hi, +-r_hi, 0).
    Let's compute the exact dual / Khachiyan on just the 2-parameter family or directly!
    Wait: on S_base (all with z=0), ANY symmetric H = block_diag(H_base, a_z) on (e_0, R^d) x R_z
    has:
      - x^T H x on S_base depends ONLY on H_base (a (d+1)x(d+1) matrix)!
      - T_+-^T H T_+- = c_hi^2 * (H_base)_{0,0} + r_hi^2 * a_z!
    Wait: maximizing det(H) = det(H_base) * a_z subject to:
      1) S_base enclosed by H_base  (which forces (H_base)_{0,0} >= 2 / ((s+1)^2 c_s^2) at optimum of S_base alone!)
      2) c_hi^2 * (H_base)_{0,0} + r_hi^2 * a_z <= 1!
    Notice: if H_base = H_0(S_base) (the basis MVEE of S_base!), then:
      (H_0)_{0,0} = (S_base^{-1} e_0)^T (S_base^{-1} e_0) = 2 / ((s+1)^2 c_s^2)!
      Wait: is a_z = (1 - c_hi^2 * (H_0)_{0,0}) / r_hi^2 ACTUALLY the exact global Origin-MVEE?!
    NO! Because we could slightly DECREASE (H_base)_{0,0} to INCREASE a_z!
    Let's solve the exact 1D optimization over lambda_0 (the dual weight on T_+ and T_-) analytically!
    In the dual: M(u) = sum_{i=0}^d u_i s_i s_i^T + w (T_+ T_+^T + T_- T_-^T) with sum u_i + 2w = 1.
    By symmetry on S_base:
      - u_0 = ... = u_{d-1} = u_e, u_d = u_bal, and T_+, T_- each have weight w.
      - Actually, if we transform by S_base^{-1} on the (e_0, R^d) block and by 1/r_hi on z:
        In transformed coords y = (S_base^{-1} x_{base}, x_z / r_hi):
        * S_base columns become e_0, ..., e_d (standard basis of R^{d+1})!
        * T_+ becomes (c_hi * v_0, +1) and T_- becomes (c_hi * v_0, -1), where v_0 = S_base^{-1} e_0
          has ||v_0||^2 = 2 / ((s+1)^2 c_s^2) =: alpha_0!
        * Then T_+ T_+^T + T_- T_-^T = block_diag(2 c_hi^2 v_0 v_0^T, 2)!
        * Let t := 2 w (total dual weight on {T_+, T_-}). Then sum u_i = 1 - t.
        * By symmetry, in transformed coords, for a given w, what are the optimal u_i?
          Wait: v_0 = (1/(c_s(s+1))) * (1, 1/s, ..., 1/s) — wait: v_0 has entries:
            v_0[bal] = 1/(c_s (s+1)), v_0[k] = 1/(c_s s (s+1)) for k=0..d-1!
          Let's just run 30 iterations of Khachiyan (takes 1ms for d=256!) or use the exact KKT!
    """
    # Exact 3-variable dual (u_e, u_bal, w) with d*u_e + u_bal + 2*w = 1!
    # Wait: let's just check with tiny 3x3 block!
    # On S_base U {T_+, T_-}, the Gram matrix of X^T diag(u) X is block-diagonal in:
    #   Block 1 (2x2): span(e_0, 1_d/s)
    #   Block 2 (1x1): span(z)
    #   Block 3 ((d-1)x(d-1) scalar!): (1_d)^perp in R^d!
    # WHOA!! IT'S A 2x2 + 1x1 + SCALAR MATRIX!! We can solve it to 1e-15 precision in 0.1ms!!
    s = int(round(sqrt(d)))
    r_s = sqrt(1.0 - c_s**2)
    r_hi = sqrt(1.0 - c_hi**2)
    D = d + 2
    # Start from uniform weights (u_e, u_bal, w)
    u_e = 1.0 / (d + 3)
    u_bal = 1.0 / (d + 3)
    w = 1.0 / (d + 3)
    # Represent X^T diag(u) X in orthonormal basis: {e_0, 1_d/s, z, (d-1) perp dirs}
    # S_base[0..d-1]: e_0 -> c_s, (1_d/s) -> r_s/s, perp norm^2 -> r_s^2 (1 - 1/d)
    #   Wait: sum_{i=0}^{d-1} e_i e_i^T = I_d = (1_d/s)(1_d/s)^T + P_perp!
    #   So d * u_e * S_e S_e^T has:
    #     (0,0): d * u_e * c_s^2
    #     (0,1): d * u_e * c_s * (r_s / s) = s * u_e * c_s * r_s
    #     (1,1): u_e * r_s^2
    #     perp:  u_e * r_s^2 * I_{d-1}
    # S_base[d]: (c_s, -r_s, 0, 0) in (e_0, 1_d/s, z, perp)!
    #   u_bal * S_bal S_bal^T has:
    #     (0,0): u_bal * c_s^2
    #     (0,1): -u_bal * c_s * r_s
    #     (1,1): u_bal * r_s^2
    # T_+ and T_-: (c_hi, 0, +-r_hi, 0)
    #   2w * (...) has:
    #     (0,0): 2 * w * c_hi^2
    #     (z,z): 2 * w * r_hi^2
    for _ in range(2000):
        m00 = (d * u_e + u_bal) * c_s**2 + 2 * w * c_hi**2
        m01 = (s * u_e - u_bal) * c_s * r_s
        m11 = (u_e + u_bal) * r_s**2
        det2 = m00 * m11 - m01**2
        i00, i01, i11 = m11 / det2, -m01 / det2, m00 / det2
        iz = 1.0 / (2 * w * r_hi**2)
        ip = 1.0 / (u_e * r_s**2)
        # g_i = x_i^T M^{-1} x_i
        g_e = i00 * c_s**2 + 2 * i01 * c_s * (r_s / s) + i11 * (r_s**2 / d) + ip * r_s**2 * (1.0 - 1.0 / d)
        g_bal = i00 * c_s**2 - 2 * i01 * c_s * r_s + i11 * r_s**2
        g_T = i00 * c_hi**2 + iz * r_hi**2
        # Multiplicative update (guaranteed monotone convergence to exact KKT!)
        u_e *= g_e / D
        u_bal *= g_bal / D
        w *= g_T / D
        tot = d * u_e + u_bal + 2 * w
        u_e /= tot; u_bal /= tot; w /= tot
        if max(abs(g_e - D), abs(g_bal - D), abs(g_T - D)) < 1e-12:
            break
    # Return H parameters: H = (1/D) * M^{-1} in {e_0, 1_d/s, z, perp} basis!
    return (i00 / D, i01 / D, i11 / D, iz / D, ip / D), (g_e / D, g_bal / D, g_T / D), (u_e, u_bal, w)

def eval_origin_score(H_params, v, d):
    h00, h01, h11, hz, hp = H_params
    s = sqrt(d)
    v0 = v[0]
    vz = v[1]
    vh = v[2:]
    v1 = np.sum(vh) / s
    vperp2 = np.dot(vh, vh) - v1**2
    return h00 * v0**2 + 2 * h01 * v0 * v1 + h11 * v1**2 + hz * vz**2 + hp * vperp2

def test_two_crown_fast(d=256, c_s=0.26, c_hi=0.76, g=0.495, c_a=0.72, ps=(0.60, 0.605, 0.61),
                        m=1000, n_plus=700, n_minus=1, add_base_guards=False, u_base=0.20, c_b=0.72, p_b=0.58):
    s = int(round(sqrt(d)))
    r_s = sqrt(1.0 - c_s**2)
    r_hi = sqrt(1.0 - c_hi**2)
    r_g = sqrt(1.0 - g**2)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    D = d + 2

    S_base = np.zeros((d + 1, D))
    for i in range(d):
        S_base[i, 0] = c_s
        S_base[i, 2 + i] = r_s
    S_base[d, 0] = c_s
    S_base[d, 2:] = -r_s / s

    T_plus = np.zeros(D); T_plus[0] = c_hi; T_plus[1] = +r_hi
    T_minus = np.zeros(D); T_minus[0] = c_hi; T_minus[1] = -r_hi
    S_aff = np.vstack([S_base, T_plus, T_minus])

    G = np.zeros((4, D))
    idx = 0
    for a in (-1, 1):
        for b in (-1, 1):
            G[idx, 0] = g
            G[idx, 2:] = r_g * (a * H[0] + b * H[1] + a * b * H[2]) / sqrt(3.0)
            idx += 1

    # Layer 1 guards: A_{j,+-}^t for T_+, T_-, and mu_hat
    A_list = []
    for h, p in zip(H, ps):
        rem = 1.0 - c_a**2 - p**2
        if rem <= 1e-9:
            return None
        q = sqrt(rem)
        for sgn_z in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D)
                v[0] = c_a
                v[1] = sgn_z * q
                v[2:] = t * p * h
                A_list.append(v)

    # Optional Layer 2 guards: B_{j,i}^t for EVERY base contact S_base[0..d]!
    if add_base_guards:
        # For S_base[d] = (c_s, 0, -r_s 1/s): put +u_base * (1/s)
        # For S_base[i] = (c_s, 0, r_s e_i): put -u_base * e_i (Wait: h_j and e_i aren't orthogonal!
        # Let's project e_i perp to h_1,h_2,h_3 or just normalize exactly!)
        rem_b = 1.0 - c_b**2 - p_b**2 - u_base**2
        if rem_b < -1e-9:
            return None
        # Add guard for S_base[d]: (c_b, 0, t*p_b*h_j + u_base*(1/s)) (exact orthogonal!)
        q_bal = sqrt(max(0.0, rem_b))
        for j_idx, h in enumerate(H):
            for sgn_z in (-1, 1):
                for t in (-1, 1):
                    v = np.zeros(D)
                    v[0] = c_b
                    v[1] = sgn_z * q_bal
                    v[2:] = t * p_b * h + u_base * np.ones(d) / s
                    A_list.append(v)
        # Add guards for S_base[i] (i=0..d-1): put -u_base * e_i_perp, where e_i_perp is e_i minus its h_j part!
        # Actually just compute exact orthogonal component in R^d:
        for j_idx, h in enumerate(H):
            for i in range(d):
                # e_i = h[i]*h + e_perp, ||e_perp||^2 = 1 - 1/d
                e_vec = np.zeros(d); e_vec[i] = 1.0
                e_perp = e_vec - h[i] * h
                e_perp /= np.linalg.norm(e_perp)
                for t in (-1, 1):
                    v = np.zeros(D)
                    v[0] = c_b
                    v[1] = 0.0
                    v[2:] = t * p_b * h - u_base * e_perp
                    # re-check unit norm (already c_b^2 + p_b^2 + u_base^2 <= 1; add residual on z if needed)
                    rem_z = 1.0 - np.dot(v, v)
                    if rem_z > 1e-12:
                        # split +-z to preserve symmetry!
                        v1 = v.copy(); v1[1] = +sqrt(rem_z)
                        v2 = v.copy(); v2[1] = -sqrt(rem_z)
                        A_list.append(v1); A_list.append(v2)
                    else:
                        A_list.append(v)

    A = np.array(A_list)
    B = np.vstack([S_aff, A])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S_base)), [n_plus, n_minus], np.ones(len(A)), np.full(4, m)]

    # 1. Safety & negative fraction
    min_safe = np.min(B @ U.T)
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2

    # 2. Exact Origin-MVEE of S_aff!
    H_params, g_S, u_S = exact_origin_mvee_two_crown(S_aff, d, c_s, c_hi)
    orig_A = max(eval_origin_score(H_params, v, d) for v in A)
    orig_G = max(eval_origin_score(H_params, v, d) for v in G)

    # 3. Exact Affine-MVEE of S_aff!
    # Analytical formula (exact, O(D) per vector!):
    # For v = (v0, vz, vh):
    #   beta_+ + beta_- = (v0 - c_s)/(c_hi - c_s) =: b_tot
    #   (beta_+ - beta_-) r_hi = vz => b_diff := vz / r_hi
    #   beta_+^2 + beta_-^2 = (b_tot^2 + b_diff^2) / 2
    #   rem_base = (1 - b_tot) on S_base!
    #   vh = sum_k alpha_k r_s e_k - alpha_bal r_s (1/s)
    #   sum_k alpha_k + alpha_bal = 1 - b_tot
    #   alpha_k = vh_k / r_s + alpha_bal / s
    #   => (1/r_s) sum vh_k + (s + 1) alpha_bal = 1 - b_tot
    #   => alpha_bal = (1 - b_tot - (s / r_s) * v1) / (s + 1)  where v1 = sum(vh)/s
    #   sum alpha_k^2 + alpha_bal^2 = ||vh||^2/r_s^2 + 2*(s/r_s)*v1*(alpha_bal/s) + (d/s^2 + 1)*alpha_bal^2
    #                               = ||vh||^2/r_s^2 + 2*(v1/r_s)*alpha_bal + 2*alpha_bal^2!
    def aff_score(v):
        v0, vz, vh = v[0], v[1], v[2:]
        b_tot = (v0 - c_s) / (c_hi - c_s)
        b_diff = vz / r_hi
        v1 = np.sum(vh) / s
        alpha_bal = (1.0 - b_tot - (s / r_s) * v1) / (s + 1)
        return 0.5 * (b_tot**2 + b_diff**2) + np.dot(vh, vh) / r_s**2 + 2.0 * (v1 / r_s) * alpha_bal + 2.0 * alpha_bal**2

    aff_A = max(aff_score(v) for v in A)
    aff_G = max(aff_score(v) for v in G)

    print(f"d={d} (base_guards={add_base_guards}, |B|={len(B)}) cs={c_s} chi={c_hi} ca={c_a} ps={ps}")
    print(f"  min_safe={min_safe:+.6f}, neg_frac={neg_frac:.6f}")
    print(f"  Origin-MVEE: S_scores={tuple(round(x,6) for x in g_S)}, max(A)={orig_A:.6f}, max(G)={orig_G:.6f}")
    print(f"  Affine-MVEE: max(A)={aff_A:.6f}, max(G)={aff_G:.6f}")

    # 4. Spectrum & Tilts!
    L, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    BM = B @ mu; GM = G @ mu
    BS = B @ S_aff.T; GS = G @ S_aff.T

    # Check ALL eigenvectors!
    ax_hits = 0; mu_real_hits = 0; c1_hits = 0; creal_hits = 0
    c1_ci = set(); creal_ci = set()
    # Vectorized check for ax and c1!
    BQ = B @ Q; GQ = G @ Q # (nB, D), (4, D)
    for ei in range(D):
        for sgn in (-1, 1):
            be = sgn * BQ[:, ei]
            ge = sgn * GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12:
                ax_hits += 1
            exp, _, _ = check_all_real_tilts_fast(be, BM, ge, GM)
            if exp:
                mu_real_hits += 1
            # Vectorized lam in {-1, 1} across ALL contacts ci!
            # ge[:, None] + lam * GS: shape (4, d+3)
            for lam in (-1.0, 1.0):
                gmax = np.max(ge[:, None] + lam * GS, axis=0)
                bmax = np.max(be[:, None] + lam * BS, axis=0)
                hits = np.where(gmax >= bmax - 1e-12)[0]
                if len(hits):
                    c1_hits += len(hits)
                    c1_ci.update(hits.tolist())
    # Also check ALL real continuum contact tilts on the 3 Walsh axes (the only axes where G has horizontal mass!)
    # Wait: check ALL eigenvectors for real contact tilts too if D <= 300? Only check top 6 + sample or check H_1,2,3 + all!
    H_lifted = np.zeros((3, D)); H_lifted[:, 2:] = H
    for j in range(3):
        # Verify H_lifted[j] is an exact eigenvector!
        v = ((U.T * counts) @ (U @ H_lifted[j]))
        lam_j = np.dot(v, H_lifted[j])
        err = np.linalg.norm(v - lam_j * H_lifted[j])
        if j == 0:
            print(f"  H[0] eigenvector residual = {err:.2e}, eigval = {lam_j:.4f}")
        for sgn in (-1, 1):
            be = sgn * (B @ H_lifted[j])
            ge = sgn * (G @ H_lifted[j])
            for ci in range(len(S_aff)):
                exp, lo, hi = check_all_real_tilts_fast(be, BS[:, ci], ge, GS[:, ci])
                if exp:
                    creal_hits += 1
                    creal_ci.add(ci)

    # Check 2-STEP tilt: w = h_1 - (T_+ + T_-)/(2 c_hi) AND w = h_1 - T_+ - T_-
    w2 = np.zeros(D); w2[2:] = H[0]; w2 = w2 - (T_plus + T_minus) / (2.0 * c_hi)
    m2 = np.max(G @ w2) - np.max(B @ w2)
    w2u = np.zeros(D); w2u[2:] = H[0]; w2u = w2u - T_plus - T_minus
    m2u = np.max(G @ w2u) - np.max(B @ w2u)
    print(f"  HITS: axes={ax_hits}, mu_real={mu_real_hits}, contact_lam+-1={c1_hits} (cis={sorted(c1_ci)[:8]}), "
          f"H_contact_ALL_real={creal_hits} (cis={sorted(creal_ci)[:8]})")
    print(f"  2-STEP POLE RECOVERY: margin(scaled)={m2:+.6f}, margin(unweighted h_1-T_+-T_-)={m2u:+.6f}")
    print(f"  Top 6 eigenvalues: {np.round(L[-6:], 4)}")

print("=== TEST 1: TWO-CROWN AT d=256 (ONLY 12 GUARDS!) vs TRACK 9 EXACT FENCE (lam in {-1,0,1}) ===")
test_two_crown_fast(d=256, c_s=0.26, c_hi=0.76, g=0.495, c_a=0.72, ps=(0.60, 0.605, 0.61),
                    m=1000, n_plus=700, n_minus=1, add_base_guards=False)

print("\n=== TEST 2: TWO-CROWN + BASE GUARDS AT d=256 vs ALL REAL CONTINUUM 1-STEP CONTACT TILTS! ===")
test_two_crown_fast(d=256, c_s=0.26, c_hi=0.76, g=0.495, c_a=0.72, ps=(0.60, 0.605, 0.61),
                    m=1000, n_plus=700, n_minus=1, add_base_guards=True, u_base=0.20, c_b=0.72, p_b=0.58)
