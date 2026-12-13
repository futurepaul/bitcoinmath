"""
Track 9 Exploration 8: Complete Computational Landscape (<5s)
1. Minimal 18-Guard Two-Crown Wall (ZERO base guards, d=256):
   Does it break 100% of Track 9's EXACT Fence (Origin-MVEE, Affine-MVEE, ALL SVD axes,
   ALL real mean tilts, AND ALL 1-step contact tilts lam in {-1, 0, 1} across ALL 259 contacts)?
2. Three-Layer Two-Crown Wall (d=256 with base guards):
   Does it break EVEN ALL CONTINUUM 1-step contact tilts (ALL real lam in R, ALL 258 eigenvectors,
   ALL 259 contacts)?
3. Paul's Exact Horizon-Tilting / False-Summit Ridge-Climbing Camera:
   Test (a) Exact First-Breakpoint Horizon Climber:
          w_{t+1} = w_t - lam_min * f_t  (move to the EXACT first point rising over false summit f_t!)
        (b) Small-step subgradient climber w_{t+1} = w_t - eta * f_t
        (c) Iterative Projection / Minimum-Norm-in-Hull (Frank-Wolfe / Wolfe) toward 0!
   against Astra Test 9, Minimal 18-Guard Two-Crown, Three-Layer Two-Crown, AND a 4-Crown stress test!
"""
import numpy as np
from math import sqrt
import time

def walsh_row(d, j):
    s = sqrt(d)
    return np.array([(-1)**((i & j).bit_count()) / s for i in range(d)])

def check_all_real_tilts_batch(be, ge, BS, GS):
    """
    Fast vectorized check: for a SINGLE direction e (be: (nB,), ge: (nG,)),
    check ALL contacts ci=0..nC-1 simultaneously for existence of ANY lambda in R with
    max_i (ge_i + lam * GS[i, ci]) >= max_j (be_j + lam * BS[j, ci]).
    Returns array of bools of length nC!
    """
    nC = BS.shape[1]
    exposed = np.zeros(nC, dtype=bool)
    for i in range(len(ge)):
        # slope: (nB, nC), rhs: (nB, 1)
        slope = GS[i][None, :] - BS
        rhs = (be - ge[i])[:, None]
        zero_bad = np.any((np.abs(slope) < 1e-12) & (rhs > 1e-12), axis=0)
        pos = slope >= 1e-12
        neg = slope <= -1e-12
        # ratios where pos / neg
        r_pos = np.where(pos, rhs / np.where(pos, slope, 1.0), -1e18)
        r_neg = np.where(neg, rhs / np.where(neg, slope, -1.0), 1e18)
        lo = np.max(r_pos, axis=0)
        hi = np.min(r_neg, axis=0)
        exposed |= (~zero_bad) & (lo <= hi + 1e-11)
    return exposed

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

def paul_horizon_climber(B, G, w0, max_steps=20, eps_overshoot=1e-4, verbose=False):
    """
    Paul's Exact Horizon-Tilting / False-Summit Ridge-Climbing Camera!
    At step t, standing at direction w_t:
      - Find maximizer f_t = argmax_{u in B U G} <u, w_t>.
      - If a point in G ties or beats B, EXPOSED! Return (True, t, margin).
      - Otherwise f_t in B is a SAFE FALSE SUMMIT.
      - Tilt away from f_t along w(lam) = w_t - lam * f_t for lam > 0,
        moving to the EXACT FIRST breakpoint lam_1 > 0 where a new point rises above f_t
        (plus a tiny eps_overshoot so the new point cleanly becomes the summit)!
    """
    U = np.vstack([B, G])
    nB = len(B)
    w = w0.copy()
    for t in range(max_steps):
        scores = U @ w
        bmax = np.max(scores[:nB])
        gmax = np.max(scores[nB:])
        if gmax >= bmax - 1e-11:
            return True, t, gmax - bmax
        bi = int(np.argmax(scores[:nB]))
        f = B[bi]
        # Breakpoints where u beats f along w - lam * f:
        # <u, w> - lam <u, f> = <f, w> - lam <f, f>
        # => lam * (1 - <u, f>) = <f, w> - <u, w>
        denom = 1.0 - (U @ f)
        numer = scores[bi] - scores
        valid = (denom > 1e-9) & (numer > 1e-11)
        if not np.any(valid):
            return False, t, gmax - bmax
        lams = np.where(valid, numer / np.where(valid, denom, 1.0), 1e18)
        lam_star = np.min(lams)
        next_idx = int(np.argmin(lams))
        if verbose:
            who = f"G[{next_idx-nB}]" if next_idx >= nB else f"B[{next_idx}]"
            print(f"    t={t}: summit=B[{bi}], lam*={lam_star:.5f} -> next={who}")
        w = w - (lam_star * (1.0 + eps_overshoot)) * f
        w = w / max(np.linalg.norm(w), 1e-12)
    scores = U @ w
    return (np.max(scores[nB:]) >= np.max(scores[:nB]) - 1e-11), max_steps, np.max(scores[nB:]) - np.max(scores[:nB])

def run_instance(name, d, c_s, c_hi, g, c_D, c_m, ps_m, c_a, ps_a,
                 add_base_guards, c_b=0.73, p_b=0.58, u_base=0.14, u_bal=0.14,
                 m=20000, n_D=16000, check_all_real=True):
    t0 = time.time()
    s = int(round(sqrt(d)))
    r_s = sqrt(1.0 - c_s**2); r_hi = sqrt(1.0 - c_hi**2); r_g = sqrt(1.0 - g**2); r_D = sqrt(1.0 - c_D**2)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z2 = walsh_row(d, 8); z3 = walsh_row(d, 16)
    D = d + 2

    S_base = np.zeros((d + 1, D))
    for i in range(d): S_base[i, 0] = c_s; S_base[i, 2 + i] = r_s
    S_base[d, 0] = c_s; S_base[d, 2:] = -r_s / s
    T_plus = np.zeros(D); T_plus[0] = c_hi; T_plus[1] = +r_hi
    T_minus = np.zeros(D); T_minus[0] = c_hi; T_minus[1] = -r_hi
    S_aff = np.vstack([S_base, T_plus, T_minus])
    D_vec = np.zeros(D); D_vec[0] = c_D; D_vec[2:] = r_D * z2

    G = np.zeros((4, D))
    idx = 0
    for a in (-1, 1):
        for b in (-1, 1):
            G[idx, 0] = g; G[idx, 2:] = r_g * (a*H[0] + b*H[1] + a*b*H[2]) / sqrt(3.0); idx += 1

    guards = []
    for h, p in zip(H, ps_m):
        q_m = sqrt(1.0 - c_m**2 - p**2)
        for t in (-1, 1):
            v = np.zeros(D); v[0] = c_m; v[2:] = t*p*h - q_m*z2; guards.append(v)
    for h, p in zip(H, ps_a):
        q_a = sqrt(1.0 - c_a**2 - p**2)
        for sgn_z in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_a; v[1] = sgn_z*q_a; v[2:] = t*p*h; guards.append(v)
    if add_base_guards:
        q_bal = sqrt(1.0 - c_b**2 - p_b**2 - u_bal**2)
        for h in H:
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_b; v[2:] = t*p_b*h + u_bal*np.ones(d)/s + q_bal*z3; guards.append(v)
        q_b = sqrt(1.0 - c_b**2 - p_b**2 - u_base**2)
        for h in H:
            for i in range(d):
                e_vec = np.zeros(d); e_vec[i] = 1.0
                e_perp = e_vec - h[i]*h; e_perp /= np.linalg.norm(e_perp)
                z_perp = z3 - np.dot(z3, h)*h - np.dot(z3, e_perp)*e_perp; z_perp /= np.linalg.norm(z_perp)
                for t in (-1, 1):
                    v = np.zeros(D); v[0] = c_b; v[2:] = t*p_b*h - u_base*e_perp + q_b*z_perp; guards.append(v)

    Guards = np.array(guards)
    B = np.vstack([S_aff, D_vec, Guards])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S_aff)), [n_D], np.ones(len(Guards)), np.full(4, m)]

    min_safe = np.min(B @ U.T)
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2
    H_params, g_S = exact_origin_mvee_two_crown(d, c_s, c_hi)
    orig_D = eval_origin_score(H_params, D_vec, d)
    orig_Guards = max(eval_origin_score(H_params, v, d) for v in Guards)
    orig_G = max(eval_origin_score(H_params, v, d) for v in G)

    def aff_score(v):
        v0, vz, vh = v[0], v[1], v[2:]
        b_tot = (v0 - c_s)/(c_hi - c_s); b_diff = vz / r_hi
        v1 = np.sum(vh)/s; alpha_bal = (1.0 - b_tot - (s/r_s)*v1)/(s + 1)
        return 0.5*(b_tot**2 + b_diff**2) + np.dot(vh, vh)/r_s**2 + 2.0*(v1/r_s)*alpha_bal + 2.0*alpha_bal**2

    aff_D = aff_score(D_vec); aff_Guards = max(aff_score(v) for v in Guards); aff_G = max(aff_score(v) for v in G)

    L, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    BM = B @ mu; GM = G @ mu
    BS = B @ S_aff.T; GS = G @ S_aff.T
    BQ = B @ Q; GQ = G @ Q

    neg_c_hits = int(np.sum(np.max(-GS, axis=0) >= np.max(-BS, axis=0) - 1e-12))
    ax_hits = 0; mu_real_hits = 0; c1_hits = 0; creal_hits = 0
    for ei in range(D):
        for sgn in (-1, 1):
            be = sgn * BQ[:, ei]; ge = sgn * GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12:
                ax_hits += 1
            if check_all_real_tilts_batch(be, ge, BM[:, None], GM[:, None])[0]:
                mu_real_hits += 1
            for lam in (-1.0, 1.0):
                c1_hits += int(np.sum(np.max(ge[:, None] + lam*GS, axis=0) >= np.max(be[:, None] + lam*BS, axis=0) - 1e-12))
            if check_all_real:
                creal_hits += int(np.sum(check_all_real_tilts_batch(be, ge, BS, GS)))

    print(f"=== {name} (d={d}, |B|={len(B)}, {time.time()-t0:.2f}s) ===")
    print(f"  min_safe={min_safe:+.6f}, neg_frac={neg_frac:.6f}")
    print(f"  Orig: S={tuple(round(x,6) for x in g_S)}, D={orig_D:.5f}, Guards={orig_Guards:.5f}, G={orig_G:.5f}")
    print(f"  Aff : D={aff_D:.5f}, Guards={aff_Guards:.5f}, G={aff_G:.5f}")
    print(f"  HITS: -c={neg_c_hits}, axes={ax_hits}, ALL_real_mu={mu_real_hits}, contact_lam+-1={c1_hits}, ALL_EIG_ALL_REAL_CONTACT={creal_hits}")

    # Test Paul's Exact Horizon-Tilting Climber from H[0]!
    e0_H = np.zeros(D); e0_H[2:] = H[0]
    ok, steps, marg = paul_horizon_climber(B, G, e0_H, max_steps=15, verbose=True)
    print(f"  [PAUL EXACT HORIZON CLIMBER from h_1]: exposed={ok}, steps={steps}, margin={marg:+.6f}")

    # Also test 2-step contact pair
    w2u = e0_H - T_plus - T_minus
    print(f"  [2-STEP CONTACT PAIR h_1 - T_+ - T_-]: margin={np.max(G@w2u)-np.max(B@w2u):+.6f}")

# 1. MINIMAL 18-GUARD TWO-CROWN WALL (ZERO BASE GUARDS!) vs Track 9 exact Fence (lam in {-1,0,1})!
run_instance("MINIMAL 18-GUARD TWO-CROWN (d=256)",
             d=256, c_s=0.26, c_hi=0.76, g=0.495,
             c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
             c_a=0.72, ps_a=(0.64, 0.645, 0.65),
             add_base_guards=False, m=20000, n_D=16000, check_all_real=True)

# 2. THREE-LAYER TWO-CROWN WALL (d=256 with base guards) vs ALL CONTINUUM 1-step contact tilts!
run_instance("THREE-LAYER TWO-CROWN CONTINUUM WALL (d=256)",
             d=256, c_s=0.26, c_hi=0.76, g=0.495,
             c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
             c_a=0.73, ps_a=(0.60, 0.605, 0.61),
             add_base_guards=True, c_b=0.73, p_b=0.58, u_base=0.14, u_bal=0.14,
             m=50000, n_D=40000, check_all_real=True)
