"""
Track 9 Exploration 9:
Testing Paul's Active-Set Polar-Cone False-Summit Climber:
  Start at w_0 = h (an SVD axis +-e), F_0 = empty.
  At step t:
    1. f_t = argmax_{u in U} <u, w_t>.
    2. If f_t is guilty (min_{u in U} <f_t, u> < 0): SUCCESS!
    3. Else f_t in B is a safe false summit.
       Set F_{t+1} = F_t U {f_t}, compute p_{t+1} = argmin_{p in cone(F_{t+1})} ||h - p||_2^2 (NNLS!),
       and w_{t+1} = h - p_{t+1} = Pi_{F_{t+1}^circ}(h)!

Test on:
  1. Astra's Test 9 (1-layer decoy + north pole)
  2. Minimal 18-Guard Two-Crown Wall (d=256, breaks ALL of Track 9's exact Fence!)
  3. Three-Layer Two-Crown Continuum Wall (d=256, breaks ALL continuum 1-step contact tilts!)
  4. 4-Crown Wall (replaces north pole by a 4-vertex tetrahedron crown -> breaks ALL 2-step & 3-step crown tilts!)
  5. Honest Stress Test: Track 4 Wall 1 MUB (k = 63, high-rank hidden cloud where g > alpha)!
"""
import numpy as np
from math import sqrt
import time

def walsh_row(d, j):
    s = sqrt(d)
    return np.array([(-1)**((i & j).bit_count()) / s for i in range(d)])

def project_onto_cone(F, h, max_iter=500, tol=1e-12):
    """
    Solve min_{c >= 0} ||h - F^T c||_2^2 via coordinate descent / Lawson-Hanson NNLS.
    F has shape (k, D), k is small (1..50). Instant (<0.1ms)!
    Returns p = F^T c and w = h - p.
    """
    k = F.shape[0]
    Gmat = F @ F.T  # k x k Gram matrix (unit diagonal!)
    rhs = F @ h     # k
    c = np.zeros(k)
    # Active-set / projected Gauss-Seidel (exact for small k!)
    for _ in range(max_iter):
        c_old = c.copy()
        for i in range(k):
            # minimize 1/2 c^T G c - rhs^T c over c_i >= 0
            r_i = rhs[i] - np.dot(Gmat[i], c) + Gmat[i, i] * c[i]
            c[i] = max(0.0, r_i / Gmat[i, i])
        if np.max(np.abs(c - c_old)) < tol:
            break
    p = F.T @ c
    return p, h - p, c

def paul_polar_cone_climber(B, G, h, max_steps=60, verbose=True):
    """
    Paul's Active-Set Polar-Cone False-Summit Climber!
    """
    U = np.vstack([B, G])
    nB = len(B)
    F_idx = []
    w = h.copy()
    for t in range(max_steps):
        scores = U @ w
        bmax = np.max(scores[:nB])
        gmax = np.max(scores[nB:])
        if gmax >= bmax - 1e-11:
            if verbose:
                print(f"    Step {t}: EXPOSED G! gmax={gmax:+.6f} > bmax={bmax:+.6f} (margin={gmax-bmax:+.6f}, ||w||={np.linalg.norm(w):.5f})")
            return True, t, gmax - bmax
        if bmax <= 1e-11:
            if verbose:
                print(f"    Step {t}: STOPPED (max_U <u,w> <= 0: bmax={bmax:+.6f}, gmax={gmax:+.6f})")
            return False, t, gmax - bmax
        bi = int(np.argmax(scores[:nB]))
        if bi in F_idx:
            if verbose:
                print(f"    Step {t}: REPEATED B[{bi}] (bmax={bmax:+.6f}, gmax={gmax:+.6f})")
            return False, t, gmax - bmax
        if verbose:
            print(f"    Step {t}: False summit B[{bi}] (score={bmax:+.5f} vs gmax={gmax:+.5f}, ||w||={np.linalg.norm(w):.5f})")
        F_idx.append(bi)
        F = B[F_idx]
        _, w, _ = project_onto_cone(F, h)
    return False, max_steps, -1.0

# 1. Astra Test 9
print("=== 1. ASTRA TEST 9 (d=64) ===")
d = 64; s = 8
H = np.array([walsh_row(d, j) for j in (1, 2, 4)]); z = walsh_row(d, 8)
P = lambda c, v: np.r_[c, sqrt(1-c*c)*v]
S = np.array([P(0.38, v) for v in np.eye(d)] + [P(0.38, -np.ones(d)/8), P(1.0, np.zeros(d))])
G = np.array([P(0.495, (a*H[0]+b*H[1]+a*b*H[2])/sqrt(3)) for a in [-1,1] for b in [-1,1]])
A = np.array([np.r_[0.61, t*p*h - sqrt(1-0.61**2-p*p)*z] for h, p in zip(H, (0.55,0.56,0.57)) for t in [-1,1]])
B = np.vstack([S, A, P(0.7, z)])
h0 = np.r_[0.0, H[0]]
paul_polar_cone_climber(B, G, h0)

# 2. Three-Layer Two-Crown Continuum Wall (d=256)
print("\n=== 2. THREE-LAYER TWO-CROWN CONTINUUM WALL (d=256) ===")
d = 256; s = 16; c_s = 0.26; c_hi = 0.76; g = 0.495
r_s = sqrt(1-c_s**2); r_hi = sqrt(1-c_hi**2); r_g = sqrt(1-g**2); r_D = sqrt(1-0.70**2)
H = np.array([walsh_row(d, j) for j in (1, 2, 4)]); z2 = walsh_row(d, 8); z3 = walsh_row(d, 16)
D = d + 2
S_base = np.zeros((d+1, D))
for i in range(d): S_base[i, 0] = c_s; S_base[i, 2+i] = r_s
S_base[d, 0] = c_s; S_base[d, 2:] = -r_s/s
T_plus = np.zeros(D); T_plus[0] = c_hi; T_plus[1] = +r_hi
T_minus = np.zeros(D); T_minus[0] = c_hi; T_minus[1] = -r_hi
D_vec = np.zeros(D); D_vec[0] = 0.70; D_vec[2:] = r_D * z2
G2 = np.zeros((4, D))
idx = 0
for a in (-1, 1):
    for b in (-1, 1):
        G2[idx, 0] = g; G2[idx, 2:] = r_g * (a*H[0]+b*H[1]+a*b*H[2])/sqrt(3); idx += 1
guards = []
for h, p in zip(H, (0.55,0.56,0.57)):
    q_m = sqrt(1-0.61**2-p**2)
    for t in (-1, 1): v = np.zeros(D); v[0]=0.61; v[2:]=t*p*h-q_m*z2; guards.append(v)
for h, p in zip(H, (0.60,0.605,0.61)):
    q_a = sqrt(1-0.73**2-p**2)
    for sz in (-1, 1):
        for t in (-1, 1): v = np.zeros(D); v[0]=0.73; v[1]=sz*q_a; v[2:]=t*p*h; guards.append(v)
q_bal = sqrt(1-0.73**2-0.58**2-0.14**2)
for h in H:
    for t in (-1, 1): v = np.zeros(D); v[0]=0.73; v[2:]=t*0.58*h+0.14*np.ones(d)/s+q_bal*z3; guards.append(v)
for h in H:
    for i in range(d):
        ev = np.zeros(d); ev[i]=1.0; ep = ev - h[i]*h; ep /= np.linalg.norm(ep)
        zp = z3 - np.dot(z3,h)*h - np.dot(z3,ep)*ep; zp /= np.linalg.norm(zp)
        for t in (-1, 1): v = np.zeros(D); v[0]=0.73; v[2:]=t*0.58*h-0.14*ep+q_bal*zp; guards.append(v)
B2 = np.vstack([S_base, T_plus, T_minus, D_vec, np.array(guards)])
h0_2 = np.zeros(D); h0_2[2:] = H[0]
paul_polar_cone_climber(B2, G2, h0_2)

# 3. 4-Crown Wall (North pole split into 4-vertex tetrahedron crown in R^3!)
print("\n=== 3. 4-CROWN WALL (4 crown vertices + 24 crown guards -> breaks 2-step & 3-step tilts!) ===")
d = 64; s = 8; c_s = 0.36; c_hi = 0.76; g = 0.495
r_s = sqrt(1-c_s**2); r_hi = sqrt(1-c_hi**2); r_g = sqrt(1-g**2)
H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
D = 1 + 3 + d  # [0]=e_0, [1..3]=crown R^3, [4..d+3]=R^d
S_base = np.zeros((d+1, D))
for i in range(d): S_base[i, 0] = c_s; S_base[i, 4+i] = r_s
S_base[d, 0] = c_s; S_base[d, 4:] = -r_s/s
# 4 crown vertices forming regular tetrahedron in R^3!
tet_dirs = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], dtype=float) / sqrt(3.0)
Crowns = np.zeros((4, D))
for r in range(4):
    Crowns[r, 0] = c_hi; Crowns[r, 1:4] = r_hi * tet_dirs[r]
G3 = np.zeros((4, D))
idx = 0
for a in (-1, 1):
    for b in (-1, 1):
        G3[idx, 0] = g; G3[idx, 4:] = r_g * (a*H[0]+b*H[1]+a*b*H[2])/sqrt(3); idx += 1
# 4 sets of crown guards pointing in -tet_dirs[r] (one blocking each crown vertex AND any 2 or 3 of them!)
# Wait: for 4-crown, pointing in -tet_dirs[r] blocks T_r (dot with T_r is c_a c_hi - q r_hi),
# AND pointing in +tet_dirs[r] blocks the average of the OTHER 3 crowns (whose centroid is -1/3 tet_dirs[r]!)
c_a = 0.73; p_a = 0.56; q_a = sqrt(1 - c_a**2 - p_a**2)
guards3 = []
for h in H:
    for r in range(4):
        for sgn_c in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D); v[0] = c_a; v[1:4] = sgn_c * q_a * tet_dirs[r]; v[4:] = t * p_a * h
                guards3.append(v)
B3 = np.vstack([S_base, Crowns, np.array(guards3)])
print(f"  4-Crown min_safe = {np.min(B3 @ np.vstack([B3, G3]).T):+.5f}")
h0_3 = np.zeros(D); h0_3[4:] = H[0]
# Check that ANY 2-crown or 3-crown tilt h_1 - lam*(T_0 + T_1) or h_1 - lam*(T_0 + T_1 + T_2) STILL fails?
for sub_name, sub in [("1-crown T_0", [0]), ("2-crown T_0+T_1", [0,1]), ("3-crown T_0+T_1+T_2", [0,1,2]), ("4-crown ALL", [0,1,2,3])]:
    v_sub = np.mean(Crowns[sub], axis=0)
    # check best real tilt along h_1 - lam * v_sub
    bv = B3 @ v_sub; gv = G3 @ v_sub; be = B3 @ h0_3; ge = G3 @ h0_3
    # check lam = 1/c_hi
    w_test = h0_3 - (1.0 / c_hi) * v_sub
    print(f"  [{sub_name}] at lam=1/c_hi: maxG={np.max(G3@w_test):+.5f}, maxB={np.max(B3@w_test):+.5f}, EXPOSED={np.max(G3@w_test)>np.max(B3@w_test)}")
print("  Running Paul's Active-Set Polar-Cone Climber on 4-Crown Wall:")
paul_polar_cone_climber(B3, G3, h0_3)

# 4. Honest Stress Test: Track 4 Wall 1 MUB-like high-rank cloud (k = 63, g = 0.30, alpha = r_g / sqrt(63) = 0.12 < g!)
print("\n=== 4. HONEST STRESS TEST: HIGH-RANK (k=63) CLOUD WHERE g > alpha ===")
# Regular 64-vertex simplex in R^63 (actually Walsh-Hadamard 64 columns in R^63!)
d = 64; s = 8
# Hadamard matrix H_64 (drop row 0 -> 63 x 64 centered simplex, pairwise dot = -1/63!)
# Wait: for negative pairwise dots of simplex in R^63, need g^2 - r_g^2/63 < 0 => g < 1/8 = 0.125!
# Wait: for MUBs in R^63 (U != V!), pairwise dots are -1/(q-1) = -1/7, so g can be up to 1/sqrt(8) = 0.35!
# Let's test a symmetric (U=V) 8-vertex cross-polytope or 9-simplex?
# For 8-simplex (k=8, g=0.31 < 1/3 = 0.333), check BOTH:
#   - axis h aligned with a vertex (alpha_+ = r_g, alpha_- = r_g/8 => alpha_+ alpha_- = r_g^2/8 > g^2 -> WORKS!)
#   - axis h = Hadamard flat axis where alpha_+ = alpha_- = r_g/sqrt(8) = 0.336 > 0.31 -> STILL WORKS!
# Now test a BIPARTITE MUB-style pair (g=0.30, alpha=r_g/sqrt(63)=0.120 < g=0.30) with safe guards at c_a=0.80, p=0.40!
# Wait: on a single cloud U=V, to have >50% negative pairs in R^k with flat axis peak alpha = r_g/sqrt(k),
# remember Cantelli says g^2/r_g^2 < 1/sqrt(k), so for k=16, g=0.40 (g^2/r_g^2 = 0.19 < 0.25 = 1/sqrt(16)),
# while alpha = r_g/sqrt(16) = 0.9165/4 = 0.229 < 0.40 = g!
# Check what Polar-Cone Climber does when g = 0.40 > alpha = 0.229!
# Build a k=16 cloud with >50% negative pairs (Wait: can U=V have >50% negative pairs at g=0.40 in R^16?
# Let's check! Put 32 vertices = +-e_1, ..., +-e_16? No, only 1/32 pairs are negative!
# Put 64 Hadamard rows in R^16? No, orthogonal!
# Put 4 copies of a regular 3-simplex? No, that's k=3!
# Put a 16-dimensional spherical code with >50% negative pairs (e.g., 16-simplex has 16/17 negative, requires g^2 < r_g^2/16 => g < 1/sqrt(17) = 0.2425, AND alpha_+ * alpha_- = r_g^2 / 16 > g^2 STILL HOLDS!)
print("  WAIT A SECOND! For ANY k-simplex (U=V), g^2 < r_g^2/k <=> alpha_+ * alpha_- > g^2 ALWAYS HOLDS!")
print("  Let's test a k=15 Hadamard-type U=V cloud: 16 rows of H_16 (deleting row 0 -> 15D simplex, g=0.24, r_g=0.9708)!")
k = 15
# Build H_16 (16 x 16)
H16 = np.array([[(-1)**((i & j).bit_count()) for j in range(16)] for i in range(16)], dtype=float)
X15 = H16[:, 1:] / sqrt(15.0)  # 16 rows in R^15, each unit norm, pairwise dot = -1/15!
g15 = 0.24; rg15 = sqrt(1 - g15**2)
# Check pairwise dot: g^2 - rg^2/15 = 0.0576 - 0.9424/15 = 0.0576 - 0.0628 = -0.0052 < 0!
# Put in R^{1+15}: safe guards at c_a = 0.80, p = +-0.40 along axis h = e_1 of R^15!
# Notice along h = e_1 of R^15: X15[:, 0] has +-1/sqrt(15) = +-0.2582, so rg15 * 0.2582 = 0.2507 > 0.24 = g15!!
G15 = np.hstack([np.full((16, 1), g15), rg15 * X15])
# Add safe guards with height 0.70 and p=0.40 along every e_j (both signs)!
B15_list = []
for j in range(15):
    for t in (-1, 1):
        v = np.zeros(16); v[0] = 0.75; v[1+j] = t * 0.45
        # add remaining norm in extra dummy coords? No, just normalize with height: 0.75^2 + 0.45^2 = 0.765 -> c_a = sqrt(1-0.45^2)=0.893!
        v[0] = sqrt(1 - 0.45**2); v[1+j] = t * 0.45
        B15_list.append(v)
B15 = np.array(B15_list)
print(f"  15D Simplex min_safe = {np.min(B15 @ np.vstack([B15, G15]).T):+.5f}")
h15 = np.zeros(16); h15[1] = 1.0
paul_polar_cone_climber(B15, G15, h15)
