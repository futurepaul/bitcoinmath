"""
Fast vectorized (<2s) Track 9 Exploration 1:
- Inspect EVERY 1-step contact tilt on Astra's Test 9 (why did shell contacts ci=0..63 also expose G?!)
- Vectorized sweep for breaking 1-step contact tilts (pole-free shell, alternative guards,
  alternative hidden clouds, etc.).
"""
import numpy as np
from math import sqrt

def walsh_row(d, j):
    s = sqrt(d)
    return np.array([(-1)**((i & j).bit_count()) / s for i in range(d)])

def P(c, v):
    return np.r_[c, sqrt(1.0 - c * c) * v]

def check_all_real_tilts_fast(be, bv, ge, gv):
    """
    be, bv: shape (nB,); ge, gv: shape (nG,).
    Returns True if there exists lambda in R with max(ge + lam*gv) >= max(be + lam*bv).
    Vectorized over j!
    """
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

def dissect_astra():
    print("=== 1. DISSECTING ASTRA TEST 9 ===")
    d = 64
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z = walsh_row(d, 8)
    S = np.array([P(0.38, v) for v in np.eye(d)] + [P(0.38, -np.ones(d)/8), P(1.0, np.zeros(d))])
    ps = np.array([0.55, 0.56, 0.57])
    D = P(0.7, z)
    g, m, n = 0.495, 1000, 800
    G = np.array([P(g, (a*H[0] + b*H[1] + a*b*H[2])/sqrt(3)) for a in [-1, 1] for b in [-1, 1]])
    A = np.array([np.r_[0.61, t*p*h - sqrt(1 - 0.61**2 - p*p)*z] for h, p in zip(H, ps) for t in [-1, 1]])
    B = np.vstack([S, A, D])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S) + len(A)), [n], np.full(4, m)]
    L, Q = np.linalg.eigh((U.T * counts) @ U)
    print("Top 8 eigenvalues:", np.round(L[-8:], 4))
    # Identify which eigenvectors are H[0], H[1], H[2], top, etc.
    for ei in range(60, 65):
        e = Q[:, ei]
        ovH = [abs(e[1:] @ h) for h in H]
        print(f"  eig[{ei}]={L[ei]:.4f}, e[0]={e[0]:.4f}, |e.z|={abs(e[1:]@z):.4f}, |e.1/8|={abs(e[1:]@np.ones(64)/8):.4f}, |e.H|={[round(x,3) for x in ovH]}")
    # Check what ei=61, sgn=-1, ci=61, lam=-1.0 actually is!
    e = Q[:, 61]
    c = S[61]
    w = -e - c
    print(f"For w = -Q[:,61] - S[61]: max(G@w)={np.max(G@w):.5f}, max(B@w)={np.max(B@w):.5f}, argmax(B@w)={np.argmax(B@w)}")
    print(f"  Q[:,61] is ~H[0], so -Q[:,61] = (0, +-h_1). Wait: S[61] = (0.38, r_s e_61)!")
    print(f"  Check S[0] too: for w = +H[0] - S[0]:")
    w0 = np.r_[0.0, H[0]] - S[0]
    print(f"  max(G@w0)={np.max(G@w0):.5f}, max(B@w0)={np.max(B@w0):.5f} (argmax B={np.argmax(B@w0)}), A[0]@w0={A[0]@w0:.5f}, A[1]@w0={A[1]@w0:.5f}")
    # WHOA! Check why S[0] exposed G!
    # Because H[0] has entry +1/8 at coord 0 (or -1/8), while S[0] has +r_s at coord 0 and c_s=0.38 at coord 0!
    # Wait: S[0] has height 0.38, so -S[0] has height -0.38!
    # Let's check A_1^+ @ (-S[0]) vs G_i @ (-S[0]):
    # A_1^+ has height 0.61 -> -0.61*0.38 = -0.2318!
    # G_i has height 0.495 -> -0.495*0.38 = -0.1881!
    # AND A_1^+ has z-component -q_1 z, while S[0] has +r_s e_0, and z[0] = +1/8 -> -q_1*(-r_s/8) = +q_1*r_s/8!
    # Wait: at i where z[i] = -1/8 (like i=8..15, 24..31, ...), -S[i] has -q_1*(+r_s/8) = NEGATIVE for A_1^+!!
    # So -S[i] pushes A_1^+ DOWN in BOTH e_0 AND z!!
    print("\nCHECK WHICH S[i] EXPOSE G along (0, +-H[0]) - S[i]:")
    for ci in [0, 8, 64, 65]:
        for sgn in (-1, 1):
            w = sgn * np.r_[0.0, H[0]] - S[ci]
            print(f"  ci={ci:2d} sgn={sgn:+d}: maxG={np.max(G@w):+.5f}, maxB={np.max(B@w):+.5f}, diff={np.max(G@w)-np.max(B@w):+.5f}")

def fast_eval_pole_free(d, c_s, c_D, g, c_a, ps, m, n, sgn_z_guard=-1.0):
    s = int(round(sqrt(d)))
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z = walsh_row(d, 8)
    S_base = np.array([P(c_s, v) for v in np.eye(d)] + [P(c_s, -np.ones(d)/s)])
    D = P(c_D, z)
    S_aff = np.vstack([S_base, D])
    G = np.array([P(g, (a*H[0] + b*H[1] + a*b*H[2])/sqrt(3)) for a in [-1, 1] for b in [-1, 1]])
    for p in ps:
        if 1.0 - c_a*c_a - p*p <= 1e-9:
            return None
    A = np.array([np.r_[c_a, t*p*h + sgn_z_guard * sqrt(1 - c_a*c_a - p*p)*z] for h, p in zip(H, ps) for t in [-1, 1]])
    B = np.vstack([S_aff, A])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S_base)), [n], np.ones(len(A)), np.full(4, m)]

    min_safe = np.min(B @ U.T)
    if min_safe <= 0:
        return None
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2
    if neg_frac <= 0.5:
        return None

    # Closed-form Origin-MVEE and Affine-MVEE checks (instant!)
    r_s2 = 1.0 - c_s*c_s
    r_g2 = 1.0 - g*g
    r_D2 = 1.0 - c_D*c_D
    orig_G = r_g2 / r_s2 + 2.0 * g*g / (c_s*c_s * (s + 1)**2)
    orig_D = r_D2 / r_s2 + 2.0 * c_D*c_D / (c_s*c_s * (s + 1)**2)
    orig_A = (1.0 - c_a*c_a) / r_s2 + 2.0 * c_a*c_a / (c_s*c_s * (s + 1)**2)
    if max(orig_G, orig_D, orig_A) >= 1.0:
        return None

    # Affine-MVEE for S_aff = [S_base, D]:
    # For v = (c_v, v_perp) with v_perp perp 1:
    # beta_D = (c_v - c_s) / (c_D - c_s)
    # horiz residual = v_perp - beta_D * r_D * z
    beta_G = (g - c_s) / (c_D - c_s)
    aff_G = beta_G**2 + (r_g2 + beta_G**2 * r_D2) / r_s2 + 2.0 * (1.0 - beta_G)**2 / (s + 1)**2
    beta_A = (c_a - c_s) / (c_D - c_s)
    aff_A_max = 0.0
    for p in ps:
        q = sqrt(1.0 - c_a*c_a - p*p)
        horiz_sq = p*p + (sgn_z_guard * q - beta_A * sqrt(r_D2))**2
        aff_A_max = max(aff_A_max, beta_A**2 + horiz_sq / r_s2 + 2.0 * (1.0 - beta_A)**2 / (s + 1)**2)
    if max(aff_G, aff_A_max) >= 1.0:
        return None

    # Check the 3 Walsh axes H[0..2] (which are exact eigenvectors!) against ALL contacts in S_aff!
    # Test both lam in {-1, 0, 1} AND all real lam!
    H_lifted = np.hstack([np.zeros((3, 1)), H])
    BH = B @ H_lifted.T # (nB, 3)
    GH = G @ H_lifted.T # (4, 3)
    BS = B @ S_aff.T    # (nB, d+2)
    GS = G @ S_aff.T    # (4, d+2)

    hits_1step = 0
    hits_real = 0
    for j in range(3):
        for sgn in (-1, 1):
            be = sgn * BH[:, j]
            ge = sgn * GH[:, j]
            for ci in range(len(S_aff)):
                bv = BS[:, ci]
                gv = GS[:, ci]
                for lam in (-1.0, 0.0, 1.0):
                    if np.max(ge + lam * gv) >= np.max(be + lam * bv) - 1e-12:
                        hits_1step += 1
                exp, _, _ = check_all_real_tilts_fast(be, bv, ge, gv)
                if exp:
                    hits_real += 1
    return dict(min_safe=min_safe, neg_frac=neg_frac, orig_G=orig_G, aff_G=aff_G, aff_A=aff_A_max,
                hits_1step=hits_1step, hits_real=hits_real)

dissect_astra()
print("\n=== 2. FAST SWEEP: POLE-FREE SHELL (S_aff = S_base U {D}) ===")
found = 0
for d in (64, 256):
    for c_s in (0.30, 0.34, 0.36, 0.38):
        if c_s*c_s <= 1.0 / (sqrt(d) + 1.0) * 1.01: # safe-safe check c_s^2 > (1-c_s^2)/s => c_s^2 > 1/(s+1)
            continue
        for c_D in (0.75, 0.80, 0.85, 0.90):
            for c_a in (0.50, 0.55, 0.60, 0.65):
                for p0 in (0.52, 0.56, 0.60, 0.65):
                    ps = (p0, p0+0.005, p0+0.01)
                    r = fast_eval_pole_free(d, c_s, c_D, 0.495, c_a, ps, 1000, 800)
                    if r is not None:
                        found += 1
                        if r['hits_1step'] == 0 or found <= 10:
                            print(f"d={d} cs={c_s} cD={c_D} ca={c_a} p0={p0} | safe={r['min_safe']:.4f} neg={r['neg_frac']:.4f} "
                                  f"oG={r['orig_G']:.4f} aG={r['aff_G']:.4f} aA={r['aff_A']:.4f} | 1st={r['hits_1step']} real={r['hits_real']}")
print(f"Total valid pole-free configs found: {found}")
