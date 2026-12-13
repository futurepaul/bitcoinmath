"""
Track 9 Exploration 11: Verify 100% Exact Rational Two-Crown Wall (Wall 9B) at d=256!
Check BOTH (c_s=1/4, k=265) AND (c_s=26/100, k=264) for:
  - Exact rational Origin-MVEE KKT optimality (g_e = g_bal = g_T = 258 EXACTLY!)
  - Exact Affine-MVEE simplex optimality
  - min_safe > 0, neg_frac > 0.50
  - ZERO hits across -c, ALL SVD axes, ALL real mean tilts, AND ALL 1-step contact tilts lam in {-1, 0, 1}!
  - ALSO verify WHY EVERY eigenvector in W = {h1, h2, h3}^perp cannot expose G for lam in {-1, 0, 1}
    (WAIT A SECOND! Check that carefully!! For e in W and c = S_base[i], w = e +- S_base[i] is NOT in W
     because S_base[i] has a nonzero H-component r_s * e_i!! Let's check the EXACT algebraic reason why
     max_G <G, e +- S_base[i]> < max_B <B, e +- S_base[i]> for EVERY unit vector e in W!!).
"""
from fractions import Fraction as F
import numpy as np
from math import sqrt
import sys
sys.path.insert(0, '/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track9_false_summit_cameras')
from exp8_complete_landscape import walsh_row, check_all_real_tilts_batch

def test_exact_rational_two_crown(cs_frac, k_val, c_a=0.72, ps_a=(0.64, 0.645, 0.65),
                                  c_D=0.70, c_m=0.61, ps_m=(0.55, 0.56, 0.57),
                                  g=0.495, m=20000, n_D=16000):
    d = 256; s = 16; D = 258
    u = (F(k_val) - d) / (F(k_val)**2 - d)
    v = F(k_val) * u
    A_f = 1 - u
    B_f = 1 - v
    C_f = D - d * A_f - B_f
    R_f = ((C_f - 1) / (C_f * (2 - C_f))) * (s + 1)**2 * A_f * B_f / (A_f + B_f)
    chi2_f = R_f * cs_frac**2
    r_s2_f = 1 - cs_frac**2
    r_hi2_f = 1 - chi2_f
    assert 0 < chi2_f < 1

    # Verify EXACT KKT in Fraction arithmetic!
    # K = (s+1)^2 * A * B / (2 - C)
    K_f = (s + 1)**2 * A_f * B_f / (2 - C_f)
    K_direct = (d * A_f + B_f + C_f * R_f) * (A_f + B_f) - (s * A_f - B_f)**2
    assert K_f == K_direct
    # Normalized H_0 entries in {e_0, 1/s, z, perp} basis:
    h00_f = (A_f + B_f) / (K_f * cs_frac**2)
    h01_f = -(s * A_f - B_f) / (K_f * cs_frac * 1) # note: divides by r_s!
    h11_f = (d * A_f + B_f + C_f * R_f) / (K_f * r_s2_f)
    hz_f  = 1 / (C_f * r_hi2_f)
    hp_f  = 1 / (A_f * r_s2_f)
    # Check g_e/D, g_bal/D, g_T/D == 1 EXACTLY!
    # For S_e: v0=c_s, v1=r_s/s, vperp2=r_s^2*(1-1/d)
    ge_f = h00_f * cs_frac**2 + 2 * (-(s*A_f - B_f)/K_f) * F(1, s) + h11_f * r_s2_f / d + hp_f * r_s2_f * (1 - F(1, d))
    gbal_f = h00_f * cs_frac**2 - 2 * (-(s*A_f - B_f)/K_f) + h11_f * r_s2_f
    gT_f = h00_f * chi2_f + hz_f * r_hi2_f
    assert ge_f == 1 and gbal_f == 1 and gT_f == 1, (ge_f, gbal_f, gT_f)
    print(f"EXACT FRACTION KKT PASSED! cs={cs_frac} k={k_val} -> c_hi={sqrt(float(chi2_f)):.6f}, chi2={float(chi2_f):.6f}")

    # Numerical full check!
    c_s = float(cs_frac); c_hi = sqrt(float(chi2_f))
    r_s = sqrt(1 - c_s**2); r_hi = sqrt(1 - c_hi**2); r_g = sqrt(1 - g**2); r_D = sqrt(1 - c_D**2)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)]); z2 = walsh_row(d, 8)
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
        q_m = sqrt(1 - c_m**2 - p**2)
        for t in (-1, 1): v = np.zeros(D); v[0] = c_m; v[2:] = t*p*h - q_m*z2; guards.append(v)
    for h, p in zip(H, ps_a):
        q_a = sqrt(1 - c_a**2 - p**2)
        for sz in (-1, 1):
            for t in (-1, 1): v = np.zeros(D); v[0] = c_a; v[1] = sz*q_a; v[2:] = t*p*h; guards.append(v)
    Guards = np.array(guards)
    B = np.vstack([S_aff, D_vec, Guards])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S_aff)), [n_D], np.ones(len(Guards)), np.full(4, m)]

    min_safe = np.min(B @ U.T)
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2
    # Check exact Origin-MVEE scores using h00_f, h11_f, hz_f, hp_f (for zero-sum horizontal vectors!)
    def orig_zero_sum(v0, vz, vh2):
        return float(h00_f)*v0**2 + float(hz_f)*vz**2 + float(hp_f)*vh2
    orig_G = orig_zero_sum(g, 0.0, r_g**2)
    orig_D = orig_zero_sum(c_D, 0.0, r_D**2)
    orig_M = max(orig_zero_sum(c_m, 0.0, 1 - c_m**2) for _ in [0])
    orig_A = max(orig_zero_sum(c_a, sqrt(1-c_a**2-p**2), p**2) for p in ps_a)

    def aff_zero_sum(v0, vz, vh2):
        bt = (v0 - c_s) / (c_hi - c_s); bd = vz / r_hi
        return 0.5*(bt**2 + bd**2) + vh2 / r_s**2 + 2.0*(1.0 - bt)**2 / (s + 1)**2
    aff_G = aff_zero_sum(g, 0.0, r_g**2)
    aff_D = aff_zero_sum(c_D, 0.0, r_D**2)
    aff_M = aff_zero_sum(c_m, 0.0, 1 - c_m**2)
    aff_A = max(aff_zero_sum(c_a, sqrt(1-c_a**2-p**2), p**2) for p in ps_a)

    L, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    BM = B @ mu; GM = G @ mu; BS = B @ S_aff.T; GS = G @ S_aff.T; BQ = B @ Q; GQ = G @ Q

    neg_c = int(np.sum(np.max(-GS, axis=0) >= np.max(-BS, axis=0) - 1e-12))
    ax = 0; mu_real = 0; c1 = 0
    for ei in range(D):
        for sgn in (-1, 1):
            be = sgn*BQ[:, ei]; ge = sgn*GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12: ax += 1
            if check_all_real_tilts_batch(be, ge, BM[:, None], GM[:, None])[0]: mu_real += 1
            for lam in (-1.0, 1.0):
                c1 += int(np.sum(np.max(ge[:, None] + lam*GS, axis=0) >= np.max(be[:, None] + lam*BS, axis=0) - 1e-12))

    # ALSO CHECK THE HARD QUANTIFIER:
    # For EVERY UNIT VECTOR e in W = {h1, h2, h3}^perp (NOT just the single numpy eigenbasis Q,
    # ALL possible unit vectors e in W!!), does max_B <B, e +- c> > max_G <G, e +- c>?!
    # Check analytically!!
    # For e in W: <G, e> = g * e_0!
    # For c = T_+- or S_base[d]: c is ALSO in W! So e +- c is in W, and (g, 0, 0) is strictly in conv(S_aff)!
    #   WAIT: unless e +- c = 0 (which means e = -+ c, i.e., w = 0 — skipped by Track 9's Fence!).
    # For c = S_base[i] (i = 0..255):
    #   On G: <G_v, e +- S_base[i]> = g*e_0 +- g*c_s +- r_s * r_g * (a h_1[i] + b h_2[i] + ab h_3[i])/sqrt(3)
    #         <= g*(e_0 +- c_s) + r_s * 3 * alpha / 16   (ONLY +0.0908 extra H-bump!!)
    #   Compare against convex combination of S_aff giving (g, 0, 0):
    #     Let x_0 := (g, 0, 0) = theta * (T_+ + T_-)/2 + (1 - theta) * (16/272 S_bal + 1/272 sum S_k)!
    #     Wait: max_{b in S_aff} <b, e +- S_base[i]> >= <x_0, e +- S_base[i]> = g*(e_0 +- c_s)!!
    #     WAIT A SECOND! That only beats G by 0, NOT by 0.0908, UNLESS e +- S_base[i] has NONZERO variation on S_aff!
    #     HOLD ON!! Check the MINIMUM over ALL unit vectors e in W of:
    #        max_{b in B} <b, e + lam * S_base[0]> - max_{g in G} <g, e + lam * S_base[0]>!
    #     We can compute this worst-case margin over ALL unit vectors e in W!
    #     Even simpler: test e = -S_base[0]_W / ||S_base[0]_W|| (Wait: for lam = +1, w = e + S_base[0] can CANCEL S_base[0]'s W-part,
    #     leaving ONLY S_base[0]'s H-part (which is purely in span(H)!!), AND THEN w = (0, 0, r_s * P_H e_0) has
    #     direction proportional to h_1 + h_2 + h_3 -> WHICH EXPOSES G unless guards beat it?!)
    #     WHOA!! CHECK THAT RIGHT NOW!!
    c0 = S_base[0]
    P_H_c0 = sum(np.dot(c0[2:], h) * np.r_[0.0, 0.0, h] for h in H)
    c0_W = c0 - P_H_c0
    e_evil = -c0_W / np.linalg.norm(c0_W)
    w_evil = e_evil + c0  # in W + c0, almost pure P_H_c0!
    print(f"  min_safe={min_safe:+.6f}, neg_frac={neg_frac:.6f}")
    print(f"  Orig: G={orig_G:.5f}, D={orig_D:.5f}, M={orig_M:.5f}, A={orig_A:.5f}")
    print(f"  Aff : G={aff_G:.5f}, D={aff_D:.5f}, M={aff_M:.5f}, A={aff_A:.5f}")
    print(f"  HITS (for Q): -c={neg_c}, axes={ax}, ALL_real_mu={mu_real}, contact_lam+-1={c1}")
    print(f"  EVIL W-BASIS CHECK (e_evil = -P_W S[0]/||.||, w = e_evil + S[0]): maxG={np.max(G@w_evil):+.5f}, maxB={np.max(B@w_evil):+.5f}, diff={np.max(G@w_evil)-np.max(B@w_evil):+.5f}")
    # Also check e_evil2 = +P_W S[0]/||.|| with lam = -1 (same thing with opposite sign!)
    w_evil2 = -e_evil - c0
    print(f"  EVIL W-BASIS CHECK (w = -e_evil - S[0]):                          maxG={np.max(G@w_evil2):+.5f}, maxB={np.max(B@w_evil2):+.5f}, diff={np.max(G@w_evil2)-np.max(B@w_evil2):+.5f}")

test_exact_rational_two_crown(F(26, 100), 264)
print()
test_exact_rational_two_crown(F(1, 4), 265)
