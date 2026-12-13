"""
Track 9 Exploration 5:
THE NEW STRONGER WALL (BREAKS ALL 1-STEP CONTACT TILTS — EVEN FOR ALL REAL lambda in R!)
vs PAUL'S 2-STEP / ITERATIVE FALSE-SUMMIT RIDGE-CLIMBING CAMERA!

Let's test BOTH:
(A) Compact Two-Crown at d = 64 (R^66) with per-contact base guards (can we kill EVERY
    1-step contact tilt w = +-e + lam * c across ALL eigenvectors e, ALL contacts c in C_orig U C_aff,
    AND ALL REAL lambda in R — while keeping min_safe > 0, neg_frac > 0.50, Origin-MVEE < 1,
    Affine-MVEE < 1, ALL SVD axes blocked, AND ALL real mean tilts blocked?!)
(B) Even simpler: WITHOUT per-contact base guards (just 12 guards!), can Two-Crown at d=256 (or d=144)
    already break Track 9's exact Fence (lam in {-1, 0, 1})?!
(C) Test Paul's FALSE-SUMMIT RIDGE CLIMBER (multiple concrete algorithmic formulations!) on it!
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

def build_two_crown_all_1step_blocker(d=64, c_s=0.36, c_hi=0.78, g=0.495,
                                      c_a=0.66, ps=(0.56, 0.565, 0.57),
                                      c_b=0.70, p_b=0.58, u_base=0.18,
                                      m=10000, n_plus=6000, n_minus=1,
                                      add_base_guards=True, check_all_eigs_real=True):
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

    A_list = []
    # Layer 1: Crown & mean guards A_{j,+-}^t (12 points)
    for h, p in zip(H, ps):
        q = sqrt(1.0 - c_a**2 - p**2)
        for sgn_z in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_a; v[1] = sgn_z * q; v[2:] = t * p * h
                A_list.append(v)

    if add_base_guards:
        # Layer 2a: Balanced-base guards (for S_base[d] = (c_s, 0, -r_s 1/s)): put +u_base * (1/s)
        q_bal = sqrt(1.0 - c_b**2 - p_b**2 - u_base**2)
        for h in H:
            for sgn_z in (-1, 1):
                for t in (-1, 1):
                    v = np.zeros(D); v[0] = c_b; v[1] = sgn_z * q_bal
                    v[2:] = t * p_b * h + u_base * np.ones(d) / s
                    A_list.append(v)
        # Layer 2b: Coordinate-base guards (for S_base[i] = (c_s, 0, r_s e_i)):
        # Put -u_base * e_i_perp (orthogonal to h_j), and put remaining norm on +-z (or 0 on z)
        # Wait: to keep B_{j,i} safe against EACH OTHER and against A, notice:
        #   if B_{j,i} has +-q_b z, then B_{j,i}(+q_b) . B_{j',i'}(-q_b) has c_b^2 - q_b^2 - ...
        #   Even better: keep q_b = 0 if c_b^2 + p_b^2 + u_base^2 = 1! Or pick small q_b so c_b^2 > q_b^2 + p_b^2!
        #   WAIT A SECOND! Check B_{j,i}^+ . B_{j,i'}^- = c_b^2 - p_b^2 - q_b^2 (when i != i')!
        #   For that to be > 0, we just need c_b^2 > p_b^2 + q_b^2 = 1 - c_b^2 - u_base^2!
        #   i.e. 2 c_b^2 + u_base^2 > 1!! At c_b = 0.72, u_base = 0.18: 2(0.5184) + 0.0324 = 1.0692 > 1!!
        #   AND for i == i': +u_base^2 helps!
        q_b = sqrt(1.0 - c_b**2 - p_b**2 - u_base**2)
        for h in H:
            for i in range(d):
                e_vec = np.zeros(d); e_vec[i] = 1.0
                e_perp = e_vec - h[i] * h
                e_perp /= np.linalg.norm(e_perp)
                for sgn_z in (-1, 1):
                    for t in (-1, 1):
                        v = np.zeros(D); v[0] = c_b; v[1] = sgn_z * q_b
                        v[2:] = t * p_b * h - u_base * e_perp
                        A_list.append(v)

    A = np.array(A_list)
    B = np.vstack([S_aff, A])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S_base)), [n_plus, n_minus], np.ones(len(A)), np.full(4, m)]

    # 1. Safety & negative fraction
    min_safe = np.min(B @ U.T)
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2

    # 2. Origin-MVEE and Affine-MVEE
    H_params, g_S = exact_origin_mvee_two_crown(d, c_s, c_hi)
    orig_A = max(eval_origin_score(H_params, v, d) for v in A)
    orig_G = max(eval_origin_score(H_params, v, d) for v in G)

    def aff_score(v):
        v0, vz, vh = v[0], v[1], v[2:]
        b_tot = (v0 - c_s) / (c_hi - c_s)
        b_diff = vz / r_hi
        v1 = np.sum(vh) / s
        alpha_bal = (1.0 - b_tot - (s / r_s) * v1) / (s + 1)
        return 0.5 * (b_tot**2 + b_diff**2) + np.dot(vh, vh) / r_s**2 + 2.0 * (v1 / r_s) * alpha_bal + 2.0 * alpha_bal**2

    aff_A = max(aff_score(v) for v in A)
    aff_G = max(aff_score(v) for v in G)

    # 3. Spectrum & Tilts!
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
                if np.any(np.max(ge[:, None] + lam * GS, axis=0) >= np.max(be[:, None] + lam * BS, axis=0) - 1e-12):
                    c1_hits += int(np.sum(np.max(ge[:, None] + lam * GS, axis=0) >= np.max(be[:, None] + lam * BS, axis=0) - 1e-12))
            if check_all_eigs_real:
                for ci in range(len(S_aff)):
                    exp, _, _ = check_all_real_tilts_fast(be, BS[:, ci], ge, GS[:, ci])
                    if exp:
                        creal_hits += 1

    print(f"=== d={d} (base_guards={add_base_guards}, |B|={len(B)}) cs={c_s} chi={c_hi} ca={c_a} cb={c_b} u={u_base} ===")
    print(f"  min_safe={min_safe:+.6f}, neg_frac={neg_frac:.6f}")
    print(f"  Origin-MVEE: S={tuple(round(x,6) for x in g_S)}, max(A)={orig_A:.6f}, max(G)={orig_G:.6f}")
    print(f"  Affine-MVEE: max(A)={aff_A:.6f}, max(G)={aff_G:.6f}")
    print(f"  Top 6 eigs: {np.round(L[-6:], 2)}")
    print(f"  HITS: axes={ax_hits}, ALL_real_mu={mu_real_hits}, contact_lam+-1={c1_hits}, ALL_EIG_ALL_REAL_CONTACT={creal_hits}")

    # Test Paul's 2-step & iterative false-summit ridge climber!
    # Algorithm P1 (Contact-pair cancellation): w = +-e - c_1 - c_2 for c_1, c_2 in C_aff
    # Algorithm P2 (Iterative False-Summit Climbing):
    #   Start at e = H[0]. Maximizer is false summit f_1 = A_{1,+}^+ (or A_{1,-}^+)!
    #   Tilt away from f_1: w_1 = e - f_1 (or project e perp f_1)!
    #   Who is the NEW maximizer f_2 along w_1?! Let's trace it!
    e0_H = np.zeros(D); e0_H[2:] = H[0]
    w_pair = e0_H - T_plus - T_minus
    print(f"  [2-STEP CONTACT PAIR] w = h_1 - T_+ - T_-:          maxG={np.max(G@w_pair):+.5f}, maxB={np.max(B@w_pair):+.5f}, EXPOSED={np.max(G@w_pair)>np.max(B@w_pair)}")
    # Trace Paul's greedy iterative false-summit climbing starting from w = e0_H!
    print("  [PAUL'S GREEDY FALSE-SUMMIT CLIMBER starting from w_0 = h_1]:")
    w = e0_H.copy()
    history = []
    for step in range(8):
        b_scores = B @ w
        g_scores = G @ w
        bmax = np.max(b_scores); gmax = np.max(g_scores)
        bi = int(np.argmax(b_scores))
        if gmax >= bmax - 1e-12:
            print(f"    Step {step}: EXPOSED HIDDEN G! gmax={gmax:+.5f} > bmax={bmax:+.5f} (margin={gmax-bmax:+.5f})")
            break
        f = B[bi]
        # Label who f is
        lbl = f"S_base[{bi}]" if bi <= d else ("T_+" if bi == d+1 else ("T_-" if bi == d+2 else f"Guard[{bi-(d+3)}]"))
        print(f"    Step {step}: False summit = {lbl} (score={bmax:+.5f} vs gmax={gmax:+.5f}, z={f[1]:+.3f}, h1={f[2:]@H[0]:+.3f})")
        history.append(f)
        # Ridge-climbing update: subtract the false summit's component or project onto orthogonal complement of visited summits?
        # Wait: if you project e0_H onto f^perp, wait: f has large h_1 component, so projecting kills h_1!
        # What if instead you subtract a positive multiple of the SUM of summits or step along w <- w - alpha * f
        # (gradient descent on the support function / cutting plane / Frank-Wolfe / separating hyperplane)?!
        # Let's test: w <- w - 0.5 * f (or step = 1.0 * f, or re-orthogonalize!)
        w = w - 0.5 * f
    return B, G, S_aff, Q, mu, H

build_two_crown_all_1step_blocker(
    d=64, c_s=0.36, c_hi=0.78, g=0.495,
    c_a=0.66, ps=(0.56, 0.565, 0.57),
    c_b=0.72, p_b=0.58, u_base=0.18,
    m=20000, n_plus=12000, n_minus=1,
    add_base_guards=True, check_all_eigs_real=True
)
