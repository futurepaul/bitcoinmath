"""
Track 9 Exploration 3: The "Two-Crown" (Pole-Free) Adversarial Eraser vs 1-Step Contact Tilts
AND Paul's 2-Step False-Summit Ridge-Climbing Camera!

Geometry in R^{d+2} = R (e_0) x R (z) x R^d (horizontal base, d = s^2 = 64):
- Base shell S_base (d+1 points in R e_0 x {0} x R^d):
    P_base(c_s, e_i) for i=0..d-1, and P_base(c_s, -1/s)
- Two-Crown top contacts (2 points in R e_0 x R z x {0}):
    T_+ = (c_hi, +r_hi, 0)
    T_- = (c_hi, -r_hi, 0)
  Total shell S_aff = S_base U {T_+, T_-} has (d+1) + 2 = d + 3 vertices in R^{d+2} -> EXACT AFFINE SIMPLEX!
- Hidden tetrahedron G (4 vertices in R e_0 x {0} x R^d):
    (g, 0, r_g * (a h_1 + b h_2 + ab h_3)/sqrt(3))
- TWO layers of guards (12 guards total: 6 for +z tilt, 6 for -z tilt!):
    A_{j,+}^t = (c_a, -q_j, t p_j h_j)
    A_{j,-}^t = (c_a, +q_j, t p_j h_j)
  Wait: check if A_{j,+}^t and A_{j,-}^t BOTH stay strictly inside BOTH Origin-MVEE AND Affine-MVEE,
  keep ALL safe dots > 0, keep >50% negative pairs, AND check ALL 1-step contact tilts!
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

def khachiyan_origin_mvee(X, tol=1e-10, max_iter=5000):
    """
    Compute Origin-MVEE of rows of X (N x D): minimize log det(H^{-1}) s.t. x_i^T H x_i <= 1.
    Dual: maximize log det(X^T diag(u) X) s.t. u >= 0, sum(u) = 1.
    Then H = (1/D) * (X^T diag(u) X)^{-1}.
    """
    N, D = X.shape
    u = np.ones(N) / N
    for it in range(max_iter):
        M = (X.T * u) @ X
        Minv = np.linalg.inv(M)
        # g_i = x_i^T Minv x_i
        g = np.einsum('ij,jk,ik->i', X, Minv, X)
        j = np.argmax(g)
        step_size = (g[j] - D) / (D * (g[j] - 1.0))
        if g[j] <= D * (1.0 + tol):
            break
        u *= (1.0 - step_size)
        u[j] += step_size
    M = (X.T * u) @ X
    H = np.linalg.inv(M) / D
    scores = np.einsum('ij,jk,ik->i', X, H, X)
    return H, u, scores

def test_two_crown(d=64, c_s=0.36, c_hi=0.78, g=0.495, c_a=0.73, ps=(0.56, 0.565, 0.57),
                   m=2000, n_plus=800, n_minus=1, verbose=True):
    s = int(round(sqrt(d)))
    r_s = sqrt(1.0 - c_s**2)
    r_hi = sqrt(1.0 - c_hi**2)
    r_g = sqrt(1.0 - g**2)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])

    # Coords: [0]=e_0, [1]=z, [2..d+1]=R^d
    D = d + 2
    S_base = np.zeros((d + 1, D))
    for i in range(d):
        S_base[i, 0] = c_s
        S_base[i, 2 + i] = r_s
    S_base[d, 0] = c_s
    S_base[d, 2:] = -r_s / s

    T_plus = np.zeros(D); T_plus[0] = c_hi; T_plus[1] = +r_hi
    T_minus = np.zeros(D); T_minus[0] = c_hi; T_minus[1] = -r_hi
    S_aff = np.vstack([S_base, T_plus, T_minus]) # (d+3) x (d+2)

    # Hidden tetrahedron G
    G = np.zeros((4, D))
    idx = 0
    for a in (-1, 1):
        for b in (-1, 1):
            G[idx, 0] = g
            G[idx, 2:] = r_g * (a * H[0] + b * H[1] + a * b * H[2]) / sqrt(3.0)
            idx += 1

    # Guards A_{j,+}^t and A_{j,-}^t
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
    A = np.array(A_list)
    B = np.vstack([S_aff, A])
    U = np.vstack([B, G])

    counts = np.r_[np.ones(len(S_base)), [n_plus, n_minus], np.ones(len(A)), np.full(4, m)]

    # 1. Safety & negative fraction
    min_safe = np.min(B @ U.T)
    neg_frac = counts @ (U @ U.T < 0) @ counts / counts.sum()**2

    # 2. Exact Affine-MVEE (simplex S_aff)
    M_aff = np.column_stack((S_aff, np.ones(len(S_aff)))).T # (D+1) x (D+1)
    y_all = np.linalg.solve(M_aff, np.column_stack((U, np.ones(len(U)))).T)
    aff_scores = np.sum(y_all**2, axis=0)
    aff_A_max = aff_scores[len(S_aff):len(B)].max()
    aff_G_max = aff_scores[len(B):].max()

    # 3. Exact Origin-MVEE of S_aff!
    # Wait: S_aff has d+3 points in R^{d+2}. Let's compute exact Origin-MVEE of S_aff via Khachiyan
    # AND verify what the closed form is!
    H_orig, u_orig, orig_S = khachiyan_origin_mvee(S_aff)
    orig_all = np.einsum('ij,jk,ik->i', U, H_orig, U)
    orig_A_max = orig_all[len(S_aff):len(B)].max()
    orig_G_max = orig_all[len(B):].max()
    orig_contacts = np.where(orig_all > 1.0 - 1e-5)[0]

    if verbose:
        print(f"=== TWO-CROWN d={d} cs={c_s} chi={c_hi} g={g} ca={c_a} ps={ps} ===")
        print(f"  min_safe={min_safe:.6f}, neg_frac={neg_frac:.6f}")
        print(f"  Affine-MVEE: max(A)={aff_A_max:.6f}, max(G)={aff_G_max:.6f}")
        print(f"  Origin-MVEE: max(S)={orig_S.max():.6f}, max(A)={orig_A_max:.6f}, max(G)={orig_G_max:.6f}")
        print(f"  Origin contacts count={len(orig_contacts)} (T_+, T_- in contacts? {d+1 in orig_contacts}, {d+2 in orig_contacts})")
        print(f"  Origin scores of T_+, T_-: {orig_S[-2]:.6f}, {orig_S[-1]:.6f}, S_base: min={orig_S[:-2].min():.6f}, max={orig_S[:-2].max():.6f}")

    if min_safe <= 0 or neg_frac <= 0.5 or max(aff_A_max, aff_G_max, orig_A_max, orig_G_max) >= 1.0 - 1e-6:
        return None

    # 4. Spectrum & Tilts!
    L, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    BM = B @ mu; GM = G @ mu
    BS = B @ S_aff.T; GS = G @ S_aff.T

    ax_hits = 0; mu_real_hits = 0; c1_hits = 0; creal_hits = 0
    c1_who = []
    creal_who = []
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
                        c1_who.append((ei, sgn, ci, lam, np.max(ge + lam*gv) - np.max(be + lam*bv)))
                exp, lo, hi = check_all_real_tilts_fast(be, bv, ge, gv)
                if exp:
                    creal_hits += 1
                    creal_who.append((ei, sgn, ci, lo, hi))
    if verbose:
        print(f"  HITS: axes={ax_hits}, mu_real={mu_real_hits}, contact_lam+-1={c1_hits}, contact_all_real={creal_hits}")
        if c1_who:
            print(f"  sample c1_who: {c1_who[:5]}")
        if creal_who:
            print(f"  unique ci in creal_who: {sorted(set(x[2] for x in creal_who))[:10]} (total {len(set(x[2] for x in creal_who))})")
            # check if T_+ (d+1) or T_- (d+2) are in creal_who!
            print(f"  T_+ ({d+1}) in creal_who? {any(x[2]==d+1 for x in creal_who)}, T_- ({d+2}) in creal_who? {any(x[2]==d+2 for x in creal_who)}")
        # Check 2-STEP tilt: w = (0, 0, h_1) - (T_+ + T_-)/(2*c_hi) = (-1, 0, h_1)!
        w2 = np.zeros(D); w2[2:] = H[0]; w2 = w2 - (T_plus + T_minus) / (2.0 * c_hi)
        print(f"  2-STEP POLE-RECOVERY w = h_1 - (T_+ + T_-)/(2 c_hi): max(G@w)={np.max(G@w2):+.6f}, max(B@w)={np.max(B@w2):+.6f}, margin={np.max(G@w2)-np.max(B@w2):+.6f}")
        # Also test unweighted 2-step sum w = h_1 - T_+ - T_-!
        w2u = np.zeros(D); w2u[2:] = H[0]; w2u = w2u - T_plus - T_minus
        print(f"  2-STEP UNWEIGHTED w = h_1 - T_+ - T_-:               max(G@w)={np.max(G@w2u):+.6f}, max(B@w)={np.max(B@w2u):+.6f}, margin={np.max(G@w2u)-np.max(B@w2u):+.6f}")

    return dict(ax=ax_hits, mu=mu_real_hits, c1=c1_hits, creal=creal_hits,
                min_safe=min_safe, neg_frac=neg_frac, aff_G=aff_G_max, aff_A=aff_A_max, orig_G=orig_G_max, orig_A=orig_A_max)

test_two_crown(d=64, c_s=0.36, c_hi=0.78, g=0.495, c_a=0.73, ps=(0.56, 0.565, 0.57), m=2000, n_plus=800, n_minus=1)
print("\n--- Testing with higher p_j and larger c_a to kill ALL lam=+-1 AND ALL real tilts on T_+, T_- ---")
for c_hi in (0.76, 0.78, 0.80):
    for c_a in (0.72, 0.74, 0.76):
        for p0 in (0.58, 0.60, 0.62, 0.64):
            r = test_two_crown(d=64, c_s=0.36, c_hi=c_hi, g=0.495, c_a=c_a, ps=(p0, p0+0.004, p0+0.008),
                               m=2000, n_plus=600, n_minus=1, verbose=False)
            if r is not None:
                print(f"VALID chi={c_hi} ca={c_a} p0={p0} | safe={r['min_safe']:.4f} neg={r['neg_frac']:.4f} "
                      f"oA={r['orig_A']:.4f} aG={r['aff_G']:.4f} aA={r['aff_A']:.4f} | "
                      f"ax={r['ax']} mu={r['mu']} c1={r['c1']} creal={r['creal']}")
