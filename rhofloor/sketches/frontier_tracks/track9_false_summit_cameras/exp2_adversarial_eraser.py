"""
Track 9 Exploration 2: Ruthless Adversarial Eraser against 1-Step Contact Tilts!
Part A: Diagnose why the first pole-free tetrahedron sweep returned 0.
Part B: Test pole-free shells (replacing north pole (1,0) by D = P(c_D, z) or rotated/lifted caps)
        with BOTH tetrahedron (k=3) AND equilateral triangle (k=2) AND multiple decoy layers!
Part C: Can we defeat ALL 1-step contact tilts w = +-e + lam * c for:
        (i)  lam in {-1, 0, 1} (Track 9's exact Fence!)
        (ii) ALL lam in R (continuum 1-step contact tilts!)?
"""
import numpy as np
from math import sqrt

def walsh_row(d, j):
    s = sqrt(d)
    return np.array([(-1)**((i & j).bit_count()) / s for i in range(d)])

def P(c, v):
    return np.r_[c, sqrt(1.0 - c * c) * v]

def check_all_real_tilts_fast(be, bv, ge, gv):
    for i in range(len(ge)):
        slope = gv[i] - bv
        rhs = be - ge[i]
        zero_mask = np.abs(slope) < 1e-13
        if np.any(zero_mask & (rhs > 1e-13)):
            continue
        pos = slope >= 1e-13
        neg = slope <= -1e-13
        lo = np.max(rhs[pos] / slope[pos]) if np.any(pos) else -1e18
        hi = np.min(rhs[neg] / slope[neg]) if np.any(neg) else 1e18
        if lo <= hi + 1e-12:
            return True, lo, hi
    return False, None, None

print("=== PART A: DIAGNOSE POLE-FREE TETRAHEDRON CONSTRAINTS ===")
# For S_aff = [S_base(c_s), D = P(c_D, z)]:
# Check Origin-MVEE and Affine-MVEE of G (height g) and A (height c_a, p h_j - q z)
# Notice: if A uses -q z and D uses +r_D z, then in Affine-MVEE:
#   beta_A = (c_a - c_s)/(c_D - c_s) > 0
#   horiz_res(A) = p h_j + (-q - beta_A r_D) z
#   so ||horiz_res(A)||^2 = p^2 + (q + beta_A r_D)^2 = (1 - c_a^2) + 2 q beta_A r_D + beta_A^2 r_D^2!
# AHA!! The +2 q beta_A r_D cross term blew up aff_A!
# Wait: what if D uses +r_D z_1, and we ALSO have a SECOND decoy D' = P(c_D', z_2) or
# what if c_a is large enough that 1 - c_a^2 is small?!
# Let's check numbers!
for d in (64, 256):
    s = int(round(sqrt(d)))
    for c_s in (0.34, 0.36):
        if c_s**2 <= 1.0/(s+1):
            continue
        r_s2 = 1 - c_s**2
        for c_D in (0.75, 0.80, 0.85, 0.90, 0.95):
            r_D2 = 1 - c_D**2
            # For triangle (k=2): g = 0.56, r_g^2 = 0.6864, peak along h_1 is r_g (wait: in 2D triangle,
            # vertices are (1,0), (-1/2, +sqrt(3)/2), (-1/2, -sqrt(3)/2)!
            # Along h_1: max is +r_g, min is -r_g/2! Along h_2: +-r_g*sqrt(3)/2!
            # Check tetrahedron first (g = 0.495) AND triangle (g = 0.56):
            for name, g in [("tet", 0.495), ("tri", 0.56)]:
                r_g2 = 1 - g**2
                orig_G = r_g2 / r_s2 + 2*g**2 / (c_s**2 * (s+1)**2)
                beta_G = (g - c_s) / (c_D - c_s)
                aff_G = beta_G**2 + (r_g2 + beta_G**2 * r_D2) / r_s2 + 2*(1-beta_G)**2 / (s+1)**2
                if orig_G < 1.0 and aff_G < 1.0:
                    # Now check best c_a, p, q for guard A = (c_a, p h_j - q z)
                    # Need p > peak (tet: 0.5017, tri: 0.8285 or 0.7175) and safety c_a*g - p*peak > 0
                    peak = sqrt(r_g2 / 3.0) if name == "tet" else sqrt(r_g2)
                    # Try c_a in [0.65, 0.85]
                    best_aff_A = 99.0
                    best_cfg = None
                    for c_a in np.linspace(0.55, 0.85, 31):
                        p_hi = min(0.70, sqrt(max(0.0, 1 - c_a**2 - 1e-4)))
                        if p_hi <= peak + 0.01:
                            continue
                        for p in np.linspace(peak + 0.01, p_hi, 20):
                            if c_a * g - p * peak <= 0.005:
                                continue
                            q = sqrt(1 - c_a**2 - p**2)
                            beta_A = (c_a - c_s) / (c_D - c_s)
                            aff_A = beta_A**2 + (p**2 + (q + beta_A*sqrt(r_D2))**2)/r_s2 + 2*(1-beta_A)**2/(s+1)**2
                            if aff_A < best_aff_A:
                                best_aff_A = aff_A
                                best_cfg = (c_a, p, q)
                    if best_aff_A < 1.0:
                        print(f"FEASIBLE {name} d={d} cs={c_s} cD={c_D} | orig_G={orig_G:.4f} aff_G={aff_G:.4f} best_aff_A={best_aff_A:.4f} cfg={tuple(round(x,3) for x in best_cfg)}")

print("\n=== PART B: WHAT IF S_aff's 66th VERTEX USES z_2 (ORTHOGONAL TO D's z_1)?! ===")
# WAIT A SECOND!!
# Suppose S_aff = S_base U {P(c_top, z_2)} where z_2 = walsh_row(d, 16) is ORTHOGONAL to z_1 = walsh_row(d, 8)!!
# And we have guards A_j^+- = (c_a, +-p_j h_j - q_1 z_1 - q_2 z_2), plus decoy D_1 = P(c_D, z_1) AND D_2 = P(c_top, z_2)!!
# Wait: check if A_j^+- can put -q_2 z_2 (small) or +q_2 z_2!
# Even better: what if A_j^+- has NO z_2 component (or +q_2 z_2), AND we add a SECOND layer of guards
# B_j^+- specifically aimed at tilting against P(c_top, z_2) (putting -q_2 z_2)?!
# Let's check! If S_aff's top vertex is T = P(c_top, z_2):
# What is <G, T>? g * c_top.
# To block (0, h_j) - lam * T (for ALL real lam, or lam=1), we need a guard X with:
#   p(X) > r_g/sqrt(3) AND <X, T> < g * c_top (or <X, h_j - T> > r_g/sqrt(3) - g*c_top)!
# Let's test BOTH:
#   (1) Blocking lam in {-1, 0, 1} for ALL contacts c in S_aff!
#   (2) Blocking ALL lam in R for ALL contacts c in S_aff!

def test_tilted_top_vertex(d=64, c_s=0.36, c_top=0.80, g=0.495, c_a=0.60, p_a=0.55, q1=0.30, q2=None,
                           use_two_layers=False, c_D=0.70, m=2000, nD=1000, nT=1):
    s = int(round(sqrt(d)))
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z1 = walsh_row(d, 8)
    z2 = walsh_row(d, 16)
    S_base = np.array([P(c_s, v) for v in np.eye(d)] + [P(c_s, -np.ones(d)/s)])
    T = P(c_top, z2)
    S_aff = np.vstack([S_base, T])
    D = P(c_D, z1)
    G = np.array([P(g, (a*H[0] + b*H[1] + a*b*H[2])/sqrt(3)) for a in [-1, 1] for b in [-1, 1]])

    ps = [p_a, p_a + 0.005, p_a + 0.01]
    A_list = []
    for h, p in zip(H, ps):
        rem = 1.0 - c_a**2 - p**2 - q1**2
        if rem < 0:
            return None
        q2_val = sqrt(rem) if q2 is None else q2
        for t in (-1, 1):
            A_list.append(np.r_[c_a, t*p*h - q1*z1 - q2_val*z2])
    A = np.array(A_list)
    B = np.vstack([S_aff, D, A])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S_base)), [nT, nD], np.ones(len(A)), np.full(4, m)]

    min_safe = np.min(B @ U.T)
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2
    # MVEE checks
    x_G = np.linalg.solve(S_base.T, G.T)
    x_rest = np.linalg.solve(S_base.T, np.vstack([T, D, A]).T)
    orig_max = max(np.sum(x_G**2, axis=0).max(), np.sum(x_rest**2, axis=0).max())
    M_aff = np.column_stack((S_aff, np.ones(len(S_aff)))).T
    y_G = np.linalg.solve(M_aff, np.column_stack((G, np.ones(len(G)))).T)
    y_rest = np.linalg.solve(M_aff, np.column_stack((np.vstack([D, A]), np.ones(1 + len(A)))).T)
    aff_max = max(np.sum(y_G**2, axis=0).max(), np.sum(y_rest**2, axis=0).max())
    if min_safe <= 0 or neg_frac <= 0.5 or orig_max >= 1.0 or aff_max >= 1.0:
        return None
    # Check spectrum & all tilts!
    L, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    # Test: axes, all real mu tilts, 1-step contact tilts (lam in {-1,0,1}), all real contact tilts!
    BM = B @ mu; GM = G @ mu
    BS = B @ S_aff.T; GS = G @ S_aff.T
    ax_hits = 0; mu_real_hits = 0; c1_hits = 0; creal_hits = 0
    c1_who = set()
    for ei in range(Q.shape[1]):
        e = Q[:, ei]
        be0 = B @ e; ge0 = G @ e
        for sgn in (-1, 1):
            be = sgn * be0; ge = sgn * ge0
            if np.max(ge) >= np.max(be) - 1e-12:
                ax_hits += 1
            exp, _, _ = check_all_real_tilts_fast(be, BM, ge, GM)
            if exp:
                mu_real_hits += 1
            for ci in range(len(S_aff)):
                bv = BS[:, ci]; gv = GS[:, ci]
                for lam in (-1.0, 1.0):
                    if np.max(ge + lam * gv) >= np.max(be + lam * bv) - 1e-12:
                        c1_hits += 1
                        c1_who.add(ci)
                exp, _, _ = check_all_real_tilts_fast(be, bv, ge, gv)
                if exp:
                    creal_hits += 1
    return dict(min_safe=min_safe, neg_frac=neg_frac, orig_max=orig_max, aff_max=aff_max,
                ax=ax_hits, mu_real=mu_real_hits, c1=c1_hits, creal=creal_hits, c1_who=sorted(c1_who)[:8])

# Check why Astra's S[0..63] exposed G even at lam=1!
# Wait: for S[i] = (c_s, r_s e_i), w = (0, h_1) - S[i] = (-c_s, h_1 - r_s e_i)!
# On G: max_G (h_1 - r_s e_i) - c_s g!
# Since e_i is a coordinate basis vector, for ANY tetrahedron vertex with h_1[i] = +1/8:
#   <G_i, e_i> = r_g * (a h_1[i] + b h_2[i] + ab h_3[i])/sqrt(3)
#   We can pick a=+1, and choose b so that b h_2[i] + ab h_3[i] is NEGATIVE (at -2/8 or 0)!
#   Wait: if h_2[i]=+1/8, h_3[i]=+1/8 and a=+1, then b=-1 gives (1 - 1 - 1)/8 = -1/8!
#   So <G_i, -r_s e_i> = +r_s r_g / (8 sqrt(3)) > 0!
# Meanwhile on A_1^+ = (c_a, +p_1 h_1 - q_1 z):
#   <A_1^+, -S[i]> = -c_a c_s - r_s (p_1 h_1[i] - q_1 z[i])!
#   Notice that AT i where h_1[i] = +1/8 and z[i] = -1/8:
#   <A_1^+, -S[i]> = -c_a c_s - r_s (p_1 + q_1)/8!
#   While <G, -S[i]> = -g c_s + r_s r_g/(8 sqrt(3))!
#   WAIT A SECOND!!
#   Look at the difference <A_1^+, (0,h_1)-S[i]> - <G, (0,h_1)-S[i]>:
#     (p_1 - r_g/sqrt(3)) - c_s*(c_a - g) - (r_s/8)*(p_1 + q_1 + r_g/sqrt(3))!
#   AHA!! Look at that (r_s / sqrt(d)) term: it shrinks as 1/sqrt(d),
#   WHILE (p_1 - r_g/sqrt(3)) - c_s*(c_a - g) DOES NOT SHRINK WITH d!!
#   HOLD EVERYTHING!! Check the sign of (p_1 - r_g/sqrt(3)) - c_s*(c_a - g)!!
#   In Astra Test 9: p_1=0.55, r_g/sqrt(3)=0.50166, c_s=0.38, c_a=0.61, g=0.495:
#     (p_1 - r_g/sqrt(3)) = +0.04834
#     c_s * (c_a - g) = 0.38 * 0.115 = +0.04370
#     DIFFERENCE = +0.00464 (that's EXACTLY what we saw for S[64]!)
#   Wait: WHY was (p_1 - r_g/sqrt(3)) > c_s * (c_a - g) POSSIBLE AT ALL?!
#   Because c_s = 0.38 < 1!!
#   Check: safety requires p_1 < (g / alpha) * c_a.
#   If we pick p_1 close to (g/alpha)*c_a, then:
#     p_1 - alpha ~ (g/alpha)*c_a - alpha.
#   We want p_1 - alpha > c_s * (c_a - g)!!
#   At c_a = 0.65, g = 0.495, alpha = 0.50166, c_s = 0.38:
#     (g/alpha)*c_a - alpha = 0.9867 * 0.65 - 0.50166 = 0.6414 - 0.5017 = +0.1397!!
#     c_s * (c_a - g) = 0.38 * 0.155 = +0.0589!!
#     MARGIN = +0.0808!! HUGE!!
#   Wait: EVEN AT lam = 1, THAT BEATS S[0..64]!!
#   LET'S TEST THAT RIGHT NOW!!

print("\n=== PART C: TESTING c_a = 0.62..0.72 TO BEAT S[0..64] AT lam=+-1 ===")
for c_top in (0.78, 0.82, 0.85):
    for c_a in (0.62, 0.65, 0.68):
        for p_a in (0.58, 0.61, 0.64):
            for q1 in (0.10, 0.25, 0.35):
                r = test_tilted_top_vertex(d=64, c_s=0.36, c_top=c_top, g=0.495, c_a=c_a, p_a=p_a, q1=q1, c_D=0.70)
                if r is not None:
                    print(f"c_top={c_top} ca={c_a} pa={p_a} q1={q1} | safe={r['min_safe']:.4f} neg={r['neg_frac']:.4f} "
                          f"o={r['orig_max']:.4f} a={r['aff_max']:.4f} | ax={r['ax']} mu={r['mu_real']} c1={r['c1']} creal={r['creal']} who={r['c1_who']}")
