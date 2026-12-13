"""
Track 9 Exploration 7:
FIXING THE -S_base[i] LEAK -> TESTING WHETHER ALL 8 BARRIERS HIT ZERO SIMULTANEOUSLY!!
(1) Test at d=64 by simply increasing u_base so B_{j,i} . S_base[i] < G . S_base[i] (while > 0)!
(2) Test at d=144 (s=12) or d=256 (s=16) where S_base[d] ITSELF beats G on -S_base[i]!!
"""
import numpy as np
from math import sqrt
import sys
sys.path.insert(0, '/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track9_false_summit_cameras')
from exp6_new_stronger_wall import walsh_row, check_all_real_tilts_fast, exact_origin_mvee_two_crown, eval_origin_score

def test_clean(d=64, c_s=0.38, c_hi=0.78, g=0.495,
               c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
               c_a=0.73, ps_a=(0.56, 0.565, 0.57),
               c_b=0.73, p_b=0.58, u_base=0.28, u_bal=0.20,
               m=20000, n_D=16000, add_base_guards=True, check_all_eigs_real=True):
    s = int(round(sqrt(d)))
    r_s = sqrt(1.0 - c_s**2)
    r_hi = sqrt(1.0 - c_hi**2)
    r_g = sqrt(1.0 - g**2)
    r_D = sqrt(1.0 - c_D**2)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z2 = walsh_row(d, 8)
    z3 = walsh_row(d, 16)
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

    D_vec = np.zeros(D); D_vec[0] = c_D; D_vec[2:] = r_D * z2

    G = np.zeros((4, D))
    idx = 0
    for a in (-1, 1):
        for b in (-1, 1):
            G[idx, 0] = g
            G[idx, 2:] = r_g * (a * H[0] + b * H[1] + a * b * H[2]) / sqrt(3.0)
            idx += 1

    guards = []
    # Layer 1: Mean guards M
    for h, p in zip(H, ps_m):
        q_m = sqrt(1.0 - c_m**2 - p**2)
        for t in (-1, 1):
            v = np.zeros(D); v[0] = c_m; v[2:] = t * p * h - q_m * z2
            guards.append(v)
    # Layer 2: Crown guards A
    for h, p in zip(H, ps_a):
        q_a = sqrt(1.0 - c_a**2 - p**2)
        for sgn_z in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_a; v[1] = sgn_z * q_a; v[2:] = t * p * h
                guards.append(v)
    # Layer 3: Base guards
    if add_base_guards:
        q_bal = sqrt(1.0 - c_b**2 - p_b**2 - u_bal**2)
        for h in H:
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_b
                v[2:] = t * p_b * h + u_bal * np.ones(d) / s + q_bal * z3
                guards.append(v)
        q_b = sqrt(1.0 - c_b**2 - p_b**2 - u_base**2)
        for h in H:
            for i in range(d):
                e_vec = np.zeros(d); e_vec[i] = 1.0
                e_perp = e_vec - h[i] * h
                e_perp /= np.linalg.norm(e_perp)
                z_perp = z3 - np.dot(z3, h) * h - np.dot(z3, e_perp) * e_perp
                z_perp /= np.linalg.norm(z_perp)
                for t in (-1, 1):
                    v = np.zeros(D); v[0] = c_b
                    v[2:] = t * p_b * h - u_base * e_perp + q_b * z_perp
                    guards.append(v)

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
        b_tot = (v0 - c_s) / (c_hi - c_s)
        b_diff = vz / r_hi
        v1 = np.sum(vh) / s
        alpha_bal = (1.0 - b_tot - (s / r_s) * v1) / (s + 1)
        return 0.5 * (b_tot**2 + b_diff**2) + np.dot(vh, vh) / r_s**2 + 2.0 * (v1 / r_s) * alpha_bal + 2.0 * alpha_bal**2

    aff_D = aff_score(D_vec)
    aff_Guards = max(aff_score(v) for v in Guards)
    aff_G = max(aff_score(v) for v in G)

    L, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    BM = B @ mu; GM = G @ mu
    BS = B @ S_aff.T; GS = G @ S_aff.T
    BQ = B @ Q; GQ = G @ Q

    ax_hits = 0; mu_real_hits = 0; c1_hits = 0; creal_hits = 0
    neg_c_hits = 0
    for ci in range(len(S_aff)):
        if np.max(-GS[:, ci]) >= np.max(-BS[:, ci]) - 1e-12:
            neg_c_hits += 1
    for ei in range(D):
        for sgn in (-1, 1):
            be = sgn * BQ[:, ei]; ge = sgn * GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12:
                ax_hits += 1
            exp, _, _ = check_all_real_tilts_fast(be, BM, ge, GM)
            if exp:
                mu_real_hits += 1
            for lam in (-1.0, 1.0):
                c1_hits += int(np.sum(np.max(ge[:, None] + lam * GS, axis=0) >= np.max(be[:, None] + lam * BS, axis=0) - 1e-12))
            if check_all_eigs_real:
                for ci in range(len(S_aff)):
                    exp, _, _ = check_all_real_tilts_fast(be, BS[:, ci], ge, GS[:, ci])
                    if exp:
                        creal_hits += 1

    print(f"=== d={d} (base_guards={add_base_guards}, |B|={len(B)}) cs={c_s} chi={c_hi} cb={c_b} u_base={u_base} ===")
    print(f"  min_safe    = {min_safe:+.6f}  (>0? {min_safe>0})")
    print(f"  neg_frac    = {neg_frac:.6f}  (>0.5? {neg_frac>0.5})")
    print(f"  Origin-MVEE : S={tuple(round(x,6) for x in g_S)}, D={orig_D:.5f}, Guards={orig_Guards:.5f}, G={orig_G:.5f}")
    print(f"  Affine-MVEE : D={aff_D:.5f}, Guards={aff_Guards:.5f}, G={aff_G:.5f}")
    print(f"  Top 6 eigs  : {np.round(L[-6:], 2)}")
    print(f"  HITS: -c={neg_c_hits}, axes={ax_hits}, ALL_real_mu={mu_real_hits}, contact_lam+-1={c1_hits}, ALL_EIG_ALL_REAL_CONTACT={creal_hits}")

    # Test 2-step & Paul's greedy climber!
    e0_H = np.zeros(D); e0_H[2:] = H[0]
    w2 = e0_H - (T_plus + T_minus) / (2 * c_hi)
    w2u = e0_H - T_plus - T_minus
    print(f"  [2-STEP CONTACT PAIR] h_1 - (T_++T_-)/(2c_hi): margin={np.max(G@w2)-np.max(B@w2):+.5f}")
    print(f"  [2-STEP UNWEIGHTED]   h_1 - T_+ - T_-:         margin={np.max(G@w2u)-np.max(B@w2u):+.5f}")
    # Also check ALL 3 Walsh axes with Paul's greedy climber!
    for step_sz in (0.3, 0.5, 0.7):
        w = e0_H.copy()
        for t in range(15):
            bmax = np.max(B @ w); gmax = np.max(G @ w)
            if gmax >= bmax - 1e-12:
                print(f"  [PAUL GREEDY step={step_sz}] EXPOSED G at step {t}! margin={gmax-bmax:+.5f}")
                break
            f = B[int(np.argmax(B @ w))]
            w = w - step_sz * f

print("--- TEST A: d=64 WITH u_base=0.285 ---")
test_clean(d=64, c_s=0.38, c_hi=0.78, g=0.495,
           c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
           c_a=0.73, ps_a=(0.56, 0.565, 0.57),
           c_b=0.73, p_b=0.58, u_base=0.285, u_bal=0.20,
           m=20000, n_D=16000, add_base_guards=True, check_all_eigs_real=True)

print("\n--- TEST B: d=256 WITHOUT BASE GUARDS (ONLY 18 GUARDS TOTAL!) vs TRACK 9 EXACT FENCE (lam in {-1,0,1}) ---")
test_clean(d=256, c_s=0.26, c_hi=0.76, g=0.495,
           c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
           c_a=0.73, ps_a=(0.62, 0.625, 0.63),
           m=20000, n_D=16000, add_base_guards=False, check_all_eigs_real=False)

print("\n--- TEST C: d=256 WITH BASE GUARDS (ALL REAL CONTINUUM CHECK!) ---")
test_clean(d=256, c_s=0.26, c_hi=0.76, g=0.495,
           c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
           c_a=0.73, ps_a=(0.60, 0.605, 0.61),
           c_b=0.73, p_b=0.58, u_base=0.14, u_bal=0.14,
           m=50000, n_D=40000, add_base_guards=True, check_all_eigs_real=False)
