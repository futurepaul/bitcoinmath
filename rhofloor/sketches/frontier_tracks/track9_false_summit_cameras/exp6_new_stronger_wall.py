"""
Track 9 Exploration 6:
TESTING THE "THREE-LAYER TWO-CROWN" COUNTEREXAMPLE AGAINST:
  1. Strict safety (min B @ U.T > 0)
  2. >50% negative ordered pairs
  3. Origin-MVEE (every non-shell point strictly interior, < 1)
  4. Affine-MVEE (every non-shell point strictly interior, < 1)
  5. ALL uncentered SVD axes +-e (for EVERY eigenbasis Q!)
  6. ALL real mean tilts +-e + lam * mu_hat (for ALL lam in R!)
  7. ALL 1-step contact tilts +-e + lam * c for ALL c in C_orig U C_aff and lam in {-1, 0, 1}
     (Track 9's exact Fence!)
  8. ALL REAL CONTINUUM 1-step contact tilts +-e + lam * c for ALL c in C_orig U C_aff and ALL lam in R!

AND testing Paul's 2-step / iterative false-summit ridge-climbing camera on it!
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

def exact_origin_mvee_two_crown(d, c_s, c_hi):
    s = int(round(sqrt(d)))
    r_s = sqrt(1.0 - c_s**2)
    r_hi = sqrt(1.0 - c_hi**2)
    D = d + 2
    u_e = 1.0 / (d + 3); u_bal = 1.0 / (d + 3); w = 1.0 / (d + 3)
    for _ in range(3000):
        m00 = (d * u_e + u_bal) * c_s**2 + 2 * w * c_hi**2
        m01 = (s * u_e - u_bal) * c_s * r_s
        m11 = (u_e + u_bal) * r_s**2
        det2 = m00 * m11 - m01**2
        i00, i01, i11 = m11 / det2, -m01 / det2, m00 / det2
        iz = 1.0 / (2 * w * r_hi**2)
        ip = 1.0 / (u_e * r_s**2)
        g_e = i00 * c_s**2 + 2 * i01 * c_s * (r_s / s) + i11 * (r_s**2 / d) + ip * r_s**2 * (1.0 - 1.0 / d)
        g_bal = i00 * c_s**2 - 2 * i01 * c_s * r_s + i11 * r_s**2
        g_T = i00 * c_hi**2 + iz * r_hi**2
        u_e *= g_e / D; u_bal *= g_bal / D; w *= g_T / D
        tot = d * u_e + u_bal + 2 * w
        u_e /= tot; u_bal /= tot; w /= tot
        if max(abs(g_e - D), abs(g_bal - D), abs(g_T - D)) < 1e-13:
            break
    return (i00 / D, i01 / D, i11 / D, iz / D, ip / D), (g_e / D, g_bal / D, g_T / D)

def eval_origin_score(H_params, v, d):
    h00, h01, h11, hz, hp = H_params
    s = sqrt(d)
    v0, vz, vh = v[0], v[1], v[2:]
    v1 = np.sum(vh) / s
    vperp2 = np.dot(vh, vh) - v1**2
    return h00 * v0**2 + 2 * h01 * v0 * v1 + h11 * v1**2 + hz * vz**2 + hp * vperp2

def test_three_layer_wall(d=64, c_s=0.38, c_hi=0.78, g=0.495,
                          # Mean decoy D on z2 = walsh(8) inside R^d, plus mean guards M
                          c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
                          # Crown guards A on z1 (coord 1)
                          c_a=0.73, ps_a=(0.56, 0.565, 0.57),
                          # Base-contact guards B_base (optional, to also break ALL real tilts on S_base!)
                          add_base_guards=True, c_b=0.73, p_b=0.58, u_base=0.16,
                          m=20000, n_D=16000):
    s = int(round(sqrt(d)))
    r_s = sqrt(1.0 - c_s**2)
    r_hi = sqrt(1.0 - c_hi**2)
    r_g = sqrt(1.0 - g**2)
    r_D = sqrt(1.0 - c_D**2)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z2 = walsh_row(d, 8)
    D = d + 2 # coord 0 = e_0, coord 1 = z1, coords 2..d+1 = R^d (contains H[0..2], z2, 1/s)

    # Shell S_aff = S_base U {T_+, T_-} (d+3 vertices in R^{d+2}: exact affine simplex!)
    S_base = np.zeros((d + 1, D))
    for i in range(d):
        S_base[i, 0] = c_s
        S_base[i, 2 + i] = r_s
    S_base[d, 0] = c_s
    S_base[d, 2:] = -r_s / s
    T_plus = np.zeros(D); T_plus[0] = c_hi; T_plus[1] = +r_hi
    T_minus = np.zeros(D); T_minus[0] = c_hi; T_minus[1] = -r_hi
    S_aff = np.vstack([S_base, T_plus, T_minus])

    # Heavy mean decoy D_vec = (c_D, 0, r_D z2)
    D_vec = np.zeros(D); D_vec[0] = c_D; D_vec[2:] = r_D * z2

    # Hidden tetrahedron G
    G = np.zeros((4, D))
    idx = 0
    for a in (-1, 1):
        for b in (-1, 1):
            G[idx, 0] = g
            G[idx, 2:] = r_g * (a * H[0] + b * H[1] + a * b * H[2]) / sqrt(3.0)
            idx += 1

    guards = []
    # Layer 1: Mean-blocking guards M_j^+- = (c_m, 0, +-p h_j - q_m z2) (6 guards, just like Astra!)
    for h, p in zip(H, ps_m):
        q_m = sqrt(1.0 - c_m**2 - p**2)
        for t in (-1, 1):
            v = np.zeros(D); v[0] = c_m; v[2:] = t * p * h - q_m * z2
            guards.append(v)

    # Layer 2: Crown-blocking guards A_{j,+-}^+- = (c_a, +-q_a, +-p h_j) (12 guards!)
    for h, p in zip(H, ps_a):
        q_a = sqrt(1.0 - c_a**2 - p**2)
        for sgn_z in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_a; v[1] = sgn_z * q_a; v[2:] = t * p * h
                guards.append(v)

    # Layer 3 (optional): Base-contact guards!
    if add_base_guards:
        # Balanced base guard for S_base[d]: (c_b, 0, +-p_b h_j + u_base (1/s) + residual on z3=walsh(16)?)
        # WAIT A SECOND!! Using z3 = walsh(16) (ONLY +q_b z3, NOT +-q_b z1!) avoids ALL -q_b^2 self-conflicts
        # AND stays inside Affine-MVEE with ZERO z1 penalty!!
        z3 = walsh_row(d, 16)
        q_bal = sqrt(1.0 - c_b**2 - p_b**2 - u_base**2)
        for h in H:
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_b
                v[2:] = t * p_b * h + u_base * np.ones(d) / s + q_bal * z3
                guards.append(v)
        # Coordinate base guards for S_base[i] (i=0..d-1): put -u_base * e_i_perp + q_b * z3 (Wait: z3[i]=+-1/s, so orthogonalize!)
        # Actually just put residual norm on +z1 and -z1? Wait: check c_b^2 - p_b^2 - q_b^2!
        # Even cleaner: put residual norm on +z3 (positive ONLY, never negative!), orthogonalized against e_i and h_j!
        # Let's check: in R^d, span(h_j, e_i) has dim 2, so projecting z3 onto {h_j, e_i}^perp gives a unit vector
        # almost identical to z3 (overlap > 1 - 2/d > 0.96)! So ALL base guards have +q_b * z3_perp and have POSITIVE dot with each other!
        for h in H:
            for i in range(d):
                e_vec = np.zeros(d); e_vec[i] = 1.0
                e_perp = e_vec - h[i] * h
                e_perp /= np.linalg.norm(e_perp)
                z_perp = z3 - np.dot(z3, h) * h - np.dot(z3, e_perp) * e_perp
                z_perp /= np.linalg.norm(z_perp)
                q_b = sqrt(1.0 - c_b**2 - p_b**2 - u_base**2)
                for t in (-1, 1):
                    v = np.zeros(D); v[0] = c_b
                    v[2:] = t * p_b * h - u_base * e_perp + q_b * z_perp
                    guards.append(v)

    Guards = np.array(guards)
    B = np.vstack([S_aff, D_vec, Guards])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S_aff)), [n_D], np.ones(len(Guards)), np.full(4, m)]

    # 1. Safety & negative fraction
    min_safe = np.min(B @ U.T)
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2

    # 2. Exact Origin-MVEE of S_aff
    H_params, g_S = exact_origin_mvee_two_crown(d, c_s, c_hi)
    orig_D = eval_origin_score(H_params, D_vec, d)
    orig_Guards = max(eval_origin_score(H_params, v, d) for v in Guards)
    orig_G = max(eval_origin_score(H_params, v, d) for v in G)

    # 3. Exact Affine-MVEE of S_aff
    def aff_score(v):
        v0, vz, vh = v[0], v[1], v[2:]
        b_tot = (v0 - c_s) / (c_hi - c_s)
        b_diff = vz / r_hi
        v1 = np.sum(vh) / s
        alpha_bal = (1.0 - b_tot - (s / r_s) * v1) / (s + 1)
        return 0.5 * (b_tot**2 + b_diff**2) + np.dot(vh, vh) / r_s**2 + 2.0 * (v1 / r_s) * alpha_bal + 2.0 * alpha_bal**2

    aff_D = aff_score(D_vec)
    aff_Guards = max(aff_score(v) for v in Guards)
    aff_G = max(aff_score(v) for v in G)

    # 4. Spectrum & ALL Tilts!
    L, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    BM = B @ mu; GM = G @ mu
    BS = B @ S_aff.T; GS = G @ S_aff.T
    BQ = B @ Q; GQ = G @ Q

    ax_hits = 0; mu_real_hits = 0; c1_hits = 0; creal_hits = 0
    for ei in range(D):
        for sgn in (-1, 1):
            be = sgn * BQ[:, ei]
            ge = sgn * GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12:
                ax_hits += 1
            exp, _, _ = check_all_real_tilts_fast(be, BM, ge, GM)
            if exp:
                mu_real_hits += 1
            for lam in (-1.0, 1.0):
                c1_hits += int(np.sum(np.max(ge[:, None] + lam * GS, axis=0) >= np.max(be[:, None] + lam * BS, axis=0) - 1e-12))
            for ci in range(len(S_aff)):
                exp, _, _ = check_all_real_tilts_fast(be, BS[:, ci], ge, GS[:, ci])
                if exp:
                    creal_hits += 1

    print(f"=== THREE-LAYER TWO-CROWN d={d} (base_guards={add_base_guards}, |B|={len(B)}) ===")
    print(f"  min_safe    = {min_safe:+.6f}  (> 0 ? {min_safe > 0})")
    print(f"  neg_frac    = {neg_frac:.6f}  (> 0.5 ? {neg_frac > 0.5})")
    print(f"  Origin-MVEE : S={tuple(round(x,6) for x in g_S)}, D={orig_D:.5f}, max(Guards)={orig_Guards:.5f}, max(G)={orig_G:.5f}")
    print(f"  Affine-MVEE : D={aff_D:.5f}, max(Guards)={aff_Guards:.5f}, max(G)={aff_G:.5f}")
    print(f"  Top 6 eigs  : {np.round(L[-6:], 2)}")
    print(f"  HITS        : axes={ax_hits}, ALL_real_mu={mu_real_hits}, contact_lam+-1={c1_hits}, ALL_EIG_ALL_REAL_CONTACT={creal_hits}")

    # 5. Test Paul's 2-step & iterative false-summit climbers!
    e0_H = np.zeros(D); e0_H[2:] = H[0]
    w2 = e0_H - (T_plus + T_minus) / (2 * c_hi)
    w2u = e0_H - T_plus - T_minus
    print(f"  [2-STEP CONTACT PAIR] h_1 - (T_++T_-)/(2c_hi): margin={np.max(G@w2)-np.max(B@w2):+.5f}")
    print(f"  [2-STEP UNWEIGHTED]   h_1 - T_+ - T_-:         margin={np.max(G@w2u)-np.max(B@w2u):+.5f}")
    # Also test greedy false-summit climber (w_{t+1} = w_t - step * f_t)
    for step_sz in (0.5, 1.0):
        w = e0_H.copy()
        for t in range(12):
            bmax = np.max(B @ w); gmax = np.max(G @ w)
            if gmax >= bmax - 1e-12:
                print(f"  [PAUL GREEDY CLIMBER step={step_sz}] EXPOSED G at step {t}! margin={gmax-bmax:+.5f}")
                break
            f = B[int(np.argmax(B @ w))]
            w = w - step_sz * f
        else:
            print(f"  [PAUL GREEDY CLIMBER step={step_sz}] Did not expose in 12 steps (last diff={gmax-bmax:+.5f})")

test_three_layer_wall(
    d=64, c_s=0.38, c_hi=0.78, g=0.495,
    c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
    c_a=0.73, ps_a=(0.56, 0.565, 0.57),
    add_base_guards=True, c_b=0.73, p_b=0.58, u_base=0.18,
    m=20000, n_D=16000
)
