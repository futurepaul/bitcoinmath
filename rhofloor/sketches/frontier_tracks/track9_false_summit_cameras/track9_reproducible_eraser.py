"""
Track 9 Reproducible Verification & Adversarial Eraser Suite (<4s runtime).

Certifies all Track 9 empirical & exact-rational claims end-to-end with explicit
strict-safety assertions (`min(B·B) > 0`, `min(B·G) > 0`, `min(G·G) < 0`, exact unit
norms) on EVERY instance, and a 100% label-free Polar-Cone Climber that checks
genuine negative neighbors (`min_j <u_peak, u_j> < 0`) without peeking at B/G labels:

  1. [WALL 9A] Astra Test 9 (d=64, R^65): exact rational Origin-MVEE + Affine-MVEE,
     strict safety, >50.55% negative pairs (12,000,000 / 23,736,384 = 50.5553%),
     0 hits on SVD + ALL real mean tilts, immediate pole-tilt escape h_1 - e_0 and
     label-free Polar-Cone Climber (1 false-summit update / 2 queries).
  2. [WALL 9B] 18-Guard Two-Crown Wall (d=256, R^258, |B|=278): EXACT Fraction
     Origin-MVEE KKT optimality (via d*A*(1-A) = B*(1-B) conic), exact Affine-MVEE
     (<0.95), >51.78% negative pairs (4,800,000,000 / 96,277^2 = 51.7841%), 0 hits
     across -c, ALL SVD axes, ALL real mean tilts, AND ALL 1-step contact tilts
     +-e + lam*c (lam in {-1, 0, 1}), yet broken by 2-step crown tilt h_1 - T_+ - T_-
     and label-free Polar-Cone Climber (2 false-summit updates / 3 queries).
  3. [WALL 9C] Three-Layer Two-Crown Continuum Wall (d=256, R^258, |B|=1820;
     floating-point numerical evidence for one numpy.linalg.eigh eigenbasis;
     modifies Wall 9B crown guards from c_a=0.72 to c_a=0.73 when adding layer 3):
     BOTH MVEEs < 1, >50.16% negative pairs (50.1643%), and 0 HITS across ALL
     133,644 real continuum 1-step contact rays +-e + lam*c (lam in R) on that
     eigenbasis, yet defeated by the label-free Polar-Cone Climber (2 false-summit
     updates / 3 queries).
  4. [ADVANCE 9B & FENCE 9] Label-free Polar-Cone Climber on the strictly-safe 15D
     Hadamard Simplex (g=0.24 < alpha=0.2507 -> exposed after 1 false-summit update /
     2 queries), plus the explicit R^4 unit-vector negative-pair cone obstruction
     witness in the g > alpha regime (g=0.30, alpha=0.12, G+.G- = -0.82 < 0), where
     the exact same label-free Polar-Cone Climber provably stalls!
"""
from fractions import Fraction as F
from math import sqrt
import time
import numpy as np


def walsh_row(d: int, j: int) -> np.ndarray:
    s = sqrt(d)
    return np.array([(-1) ** ((i & j).bit_count()) / s for i in range(d)])


def assert_strict_safety(B: np.ndarray, G: np.ndarray, label: str):
    """Verify unit norms, strict mutual safety of B, strict B-G safety, and genuine G-G negativity."""
    assert np.allclose(np.sum(B ** 2, axis=1), 1.0, atol=1e-12), f"{label}: non-unit B"
    assert np.allclose(np.sum(G ** 2, axis=1), 1.0, atol=1e-12), f"{label}: non-unit G"
    min_bb = float(np.min(B @ B.T))
    min_bg = float(np.min(B @ G.T))
    min_gg = float(np.min(G @ G.T))
    assert min_bb > 0.0, f"{label}: B not mutually safe (min B.B = {min_bb})"
    assert min_bg > 0.0, f"{label}: B not safe against G (min B.G = {min_bg})"
    assert min_gg < 0.0, f"{label}: G has no negative pair (min G.G = {min_gg})"
    return min_bb, min_bg, min_gg


def check_all_real_tilts_batch(be: np.ndarray, ge: np.ndarray,
                               bv: np.ndarray, gv: np.ndarray,
                               tol: float = 1e-12) -> np.ndarray:
    """
    Floating-point continuum test (one fixed eigenbasis): for each column k in 0..K-1,
    returns True iff there exists lam in R such that
    max_G (ge + lam * gv[:,k]) >= max_B (be + lam * bv[:,k]) within numerical tolerance.
    """
    nG = ge.shape[0]
    K = bv.shape[1]
    hit = np.zeros(K, dtype=bool)
    for gi in range(nG):
        dslope = bv - gv[gi, None, :]          # (nB, K)
        dint = ge[gi] - be[:, None]            # (nB, K)
        lo = np.full(K, -np.inf)
        hi = np.full(K, +np.inf)
        infeas = np.zeros(K, dtype=bool)
        pos = dslope > tol
        neg = dslope < -tol
        zero = (~pos) & (~neg)
        infeas |= np.any(zero & (dint < -tol), axis=0)
        with np.errstate(divide='ignore', invalid='ignore'):
            ratios = np.where(pos | neg, dint / dslope, 0.0)
        hi = np.minimum(hi, np.min(np.where(pos, ratios, np.inf), axis=0))
        lo = np.maximum(lo, np.max(np.where(neg, ratios, -np.inf), axis=0))
        hit |= (~infeas) & (lo <= hi + 1e-11)
    return hit


def project_onto_cone(Fmat: np.ndarray, h: np.ndarray,
                      max_iter: int = 500, tol: float = 1e-12):
    """Projected Gauss-Seidel NNLS: min_{c >= 0} ||h - F^T c||_2^2."""
    k = Fmat.shape[0]
    Gmat = Fmat @ Fmat.T
    rhs = Fmat @ h
    c = np.zeros(k)
    for _ in range(max_iter):
        c_old = c.copy()
        for i in range(k):
            r_i = rhs[i] - np.dot(Gmat[i], c) + Gmat[i, i] * c[i]
            c[i] = max(0.0, r_i / Gmat[i, i])
        if np.max(np.abs(c - c_old)) < tol:
            break
    p = Fmat.T @ c
    return p, h - p, c


def paul_polar_cone_climber(U: np.ndarray, h: np.ndarray, max_steps: int = 50):
    """
    Label-free Active-Set Polar-Cone False-Summit Climber: w_t = Pi_{F_t^circ}(h).

    Takes ONLY the unlabeled point matrix U and starting unit vector h.
    At each query t:
      - picks peak_idx = argmax_i <U[i], w_t>,
      - tests genuinely whether U[peak_idx] has any negative neighbor in U
        (min_j <U[peak_idx], U[j]> < -1e-12), with ZERO peeking at B/G labels!
      - if negative neighbor found: returns (True, t_updates, total_queries, peak_idx, min_nbr, ||w||).
      - otherwise adds peak_idx as a safe false summit to F_t and projects h onto cone(U[F_t]).
    """
    F_idx = []
    w = h.copy()
    for t in range(max_steps):
        scores = U @ w
        peak_idx = int(np.argmax(scores))
        peak_score = float(scores[peak_idx])
        min_nbr = float(np.min(U @ U[peak_idx]))
        if min_nbr < -1e-12:
            return True, t, t + 1, peak_idx, min_nbr, float(np.linalg.norm(w))
        if peak_score <= 1e-11 or peak_idx in F_idx:
            return False, t, t + 1, peak_idx, min_nbr, float(np.linalg.norm(w))
        F_idx.append(peak_idx)
        _, w, _ = project_onto_cone(U[F_idx], h)
    return False, max_steps, max_steps, -1, 0.0, float(np.linalg.norm(w))


def run_wall_9A():
    print("=== 1. [WALL 9A] ASTRA TEST 9 (d=64, R^65) ===")
    d = 64; s = 8
    cs = F(38, 100); rs2 = 1 - cs**2
    g = F(495, 1000)
    cD = F(7, 10)
    ca = F(61, 100)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z = walsh_row(d, 8)
    P = lambda c, v: np.r_[c, sqrt(1.0 - c * c) * v]
    S = np.array([P(float(cs), v) for v in np.eye(d)]
                 + [P(float(cs), -np.ones(d) / s), P(1.0, np.zeros(d))])
    G = np.array([P(float(g), (a * H[0] + b * H[1] + a * b * H[2]) / sqrt(3.0))
                  for a in (-1, 1) for b in (-1, 1)])
    A = np.array([np.r_[float(ca), t * p * h - sqrt(1.0 - float(ca)**2 - p * p) * z]
                  for h, p in zip(H, (0.55, 0.56, 0.57)) for t in (-1, 1)])
    Dvec = P(float(cD), z)
    B = np.vstack([S, A, Dvec])
    U = np.vstack([B, G])
    counts = np.r_[np.ones(len(S) + len(A)), [800.0], np.full(4, 1000.0)]

    min_bb, min_bg, min_gg = assert_strict_safety(B, G, "Wall 9A")
    min_safe = min(min_bb, min_bg)

    # Exact rational Origin-MVEE and lifted/true Affine-MVEE checks:
    def orig_score(c_f):
        return (1 - c_f**2) / rs2 + 2 * c_f**2 / (cs**2 * (s + 1)**2)
    def aff_lift_score(c_f):
        return ((c_f - cs) / (1 - cs))**2 + (1 - c_f**2) / rs2 + 2 * ((1 - c_f) / (1 - cs))**2 / (s + 1)**2
    def aff_true_score(c_f):
        return F(66, 65) * aff_lift_score(c_f) - F(1, 65)

    assert orig_score(g) < F(93, 100) and orig_score(cD) < F(93, 100) and orig_score(ca) < F(93, 100)
    assert aff_lift_score(g) < F(94, 100) and aff_lift_score(cD) < F(94, 100) and aff_lift_score(ca) < F(94, 100)
    assert aff_true_score(g) < F(94, 100) and aff_true_score(cD) < F(94, 100) and aff_true_score(ca) < F(94, 100)

    neg_pairs = int(round(float(counts @ (U @ U.T < 0) @ counts)))
    total_pairs = int(round(float(counts.sum() ** 2)))
    neg_frac = neg_pairs / total_pairs
    assert neg_pairs == 12000000 and total_pairs == 23736384
    assert min_safe > 0.014 and neg_frac > 0.5055

    _, Q = np.linalg.eigh((U.T * counts) @ U)
    mu = counts @ U / np.linalg.norm(counts @ U)
    BQ, GQ = B @ Q, G @ Q
    BM, GM = B @ mu, G @ mu
    ax_hits = 0; mu_hits = 0
    for ei in range(d + 1):
        for sgn in (-1, 1):
            be, ge = sgn * BQ[:, ei], sgn * GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12:
                ax_hits += 1
            if check_all_real_tilts_batch(be, ge, BM[:, None], GM[:, None])[0]:
                mu_hits += 1
    assert ax_hits == 0 and mu_hits == 0

    w_pole = np.r_[-1.0, H[0]]
    pole_margin = float(np.max(G @ w_pole) - np.max(B @ w_pole))
    ok, updates, queries, pidx, mnbr, _ = paul_polar_cone_climber(U, np.r_[0.0, H[0]])
    assert pole_margin > 0.06 and ok and updates == 1 and queries == 2 and pidx >= len(B)
    print(f"  strict_safety: min(B.B)={min_bb:+.6f}, min(B.G)={min_bg:+.6f}, min(G.G)={min_gg:+.6f}")
    print(f"  neg_frac={neg_pairs}/{total_pairs} = {neg_frac:.7f} (>0.5055)")
    print(f"  EXACT Q Orig-MVEE: G={float(orig_score(g)):.5f}, D={float(orig_score(cD)):.5f}, A={float(orig_score(ca)):.5f} (all <0.93)")
    print(f"  EXACT Q Aff -MVEE: G={float(aff_true_score(g)):.5f} (lift {float(aff_lift_score(g)):.5f}), D={float(aff_true_score(cD)):.5f}, A={float(aff_true_score(ca)):.5f} (all <0.94)")
    print(f"  HITS: SVD_axes={ax_hits}, ALL_real_mean_tilts={mu_hits}")
    print(f"  Pole contact escape w=h_1-e_0: margin={pole_margin:+.5f}; Label-free Climber: exposed={ok} ({updates} update / {queries} queries, min_nbr={mnbr:+.5f})\n")


def build_two_crown_base():
    d = 256; s = 16; D = 258
    cs_f = F(13, 50); k_val = 264
    u = (F(k_val) - d) / (F(k_val)**2 - d)
    A_f = 1 - u; B_f = 1 - F(k_val) * u; C_f = D - d * A_f - B_f
    R_f = ((C_f - 1) / (C_f * (2 - C_f))) * (s + 1)**2 * A_f * B_f / (A_f + B_f)
    chi2_f = R_f * cs_f**2
    rs2_f = 1 - cs_f**2
    rhi2_f = 1 - chi2_f
    K_f = (s + 1)**2 * A_f * B_f / (2 - C_f)
    h00_f = (A_f + B_f) / (K_f * cs_f**2)
    h11_f = (d * A_f + B_f + C_f * R_f) / (K_f * rs2_f)
    hz_f = 1 / (C_f * rhi2_f)
    hp_f = 1 / (A_f * rs2_f)
    # Exact Fraction KKT check (g_e = g_bal = g_T = 1 IDENTICALLY!)
    ge_f = h00_f * cs_f**2 + 2 * (-(s * A_f - B_f) / K_f) * F(1, s) + h11_f * rs2_f / d + hp_f * rs2_f * (1 - F(1, d))
    gbal_f = h00_f * cs_f**2 - 2 * (-(s * A_f - B_f) / K_f) + h11_f * rs2_f
    gT_f = h00_f * chi2_f + hz_f * rhi2_f
    assert ge_f == 1 and gbal_f == 1 and gT_f == 1

    cs = float(cs_f); rs = sqrt(float(rs2_f))
    chi = sqrt(float(chi2_f)); rhi = sqrt(float(rhi2_f))
    g = 0.495; rg = sqrt(1 - g**2); cD = 0.70; rD = sqrt(1 - cD**2)
    H = np.array([walsh_row(d, j) for j in (1, 2, 4)])
    z2 = walsh_row(d, 8); z3 = walsh_row(d, 16)
    S_base = np.zeros((d + 1, D))
    for i in range(d):
        S_base[i, 0] = cs; S_base[i, 2 + i] = rs
    S_base[d, 0] = cs; S_base[d, 2:] = -rs / s
    T_p = np.zeros(D); T_p[0] = chi; T_p[1] = +rhi
    T_m = np.zeros(D); T_m[0] = chi; T_m[1] = -rhi
    S_aff = np.vstack([S_base, T_p, T_m])
    D_vec = np.zeros(D); D_vec[0] = cD; D_vec[2:] = rD * z2
    G = np.zeros((4, D))
    idx = 0
    for a in (-1, 1):
        for b in (-1, 1):
            G[idx, 0] = g
            G[idx, 2:] = rg * (a * H[0] + b * H[1] + a * b * H[2]) / sqrt(3.0)
            idx += 1
    w_orig = np.r_[np.full(d, float(A_f) / D), [float(B_f) / D, float(C_f) / (2 * D), float(C_f) / (2 * D)]]
    M_orig = (S_aff.T * w_orig) @ S_aff
    H0_mat = np.linalg.inv(M_orig) / D
    S_lift = np.vstack([np.ones((1, len(S_aff))), S_aff.T])  # (D+1) x (D+1)
    S_lift_inv = np.linalg.inv(S_lift)
    Haff_mat = S_lift_inv.T @ S_lift_inv
    assert np.allclose(np.einsum('ij,jk,ik->i', S_aff, H0_mat, S_aff), 1.0, atol=1e-12)
    mvee_params = (H0_mat, Haff_mat, D)
    return d, s, D, S_aff, T_p, T_m, D_vec, G, H, z2, z3, mvee_params


def eval_mvee(vec: np.ndarray, mvee_params):
    H0_mat, Haff_mat, D = mvee_params
    orig = float(vec @ (H0_mat @ vec))
    xl = np.r_[1.0, vec]
    aff_lift = float(xl @ (Haff_mat @ xl))
    aff_true = ((D + 1.0) / D) * aff_lift - (1.0 / D)
    return orig, aff_lift, aff_true


def run_wall_9B_and_9C():
    d, s, D, S_aff, T_p, T_m, D_vec, G, H, z2, z3, mp = build_two_crown_base()

    # Wall 9B: 6 mean-tilt guards M + 12 crown guards A = 18 guards
    guards_9B = []
    for h, p in zip(H, (0.55, 0.56, 0.57)):
        qm = sqrt(1 - 0.61**2 - p**2)
        for t in (-1, 1):
            v = np.zeros(D); v[0] = 0.61; v[2:] = t * p * h - qm * z2
            guards_9B.append(v)
    for h, p in zip(H, (0.640, 0.645, 0.650)):
        qa = sqrt(1 - 0.72**2 - p**2)
        for sz in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D); v[0] = 0.72; v[1] = sz * qa; v[2:] = t * p * h
                guards_9B.append(v)
    Guards_9B = np.array(guards_9B)
    B_9B = np.vstack([S_aff, D_vec, Guards_9B])
    U_9B = np.vstack([B_9B, G])
    counts_9B = np.r_[np.ones(len(S_aff)), [16000.0], np.ones(len(Guards_9B)), np.full(4, 20000.0)]

    print("=== 2. [WALL 9B] 18-GUARD TWO-CROWN WALL (d=256, R^258, |B|=278) ===")
    min_bb, min_bg, min_gg = assert_strict_safety(B_9B, G, "Wall 9B")
    min_safe = min(min_bb, min_bg)
    neg_pairs = int(round(float(counts_9B @ (U_9B @ U_9B.T < 0) @ counts_9B)))
    total_pairs = int(round(float(counts_9B.sum() ** 2)))
    neg_frac = neg_pairs / total_pairs
    assert neg_pairs == 4800000000 and total_pairs == 96277 ** 2
    orig_max = max(eval_mvee(v, mp)[0] for v in np.vstack([D_vec, Guards_9B, G]))
    aff_lift_max = max(eval_mvee(v, mp)[1] for v in np.vstack([D_vec, Guards_9B, G]))
    aff_true_max = max(eval_mvee(v, mp)[2] for v in np.vstack([D_vec, Guards_9B, G]))
    _, Q = np.linalg.eigh((U_9B.T * counts_9B) @ U_9B)
    mu = counts_9B @ U_9B / np.linalg.norm(counts_9B @ U_9B)
    BQ, GQ = B_9B @ Q, G @ Q
    BM, GM = B_9B @ mu, G @ mu
    BS, GS = B_9B @ S_aff.T, G @ S_aff.T
    neg_c = int(np.sum(np.max(-GS, axis=0) >= np.max(-BS, axis=0) - 1e-12))
    ax = 0; mu_r = 0; c1 = 0
    for ei in range(D):
        for sgn in (-1, 1):
            be, ge = sgn * BQ[:, ei], sgn * GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12: ax += 1
            if check_all_real_tilts_batch(be, ge, BM[:, None], GM[:, None])[0]: mu_r += 1
            for lam in (-1.0, 1.0):
                c1 += int(np.sum(np.max(ge[:, None] + lam * GS, axis=0) >= np.max(be[:, None] + lam * BS, axis=0) - 1e-12))
    assert min_safe > 0.009 and neg_frac > 0.5178 and orig_max < 0.84 and aff_lift_max < 0.95 and aff_true_max < 0.95
    assert neg_c == 0 and ax == 0 and mu_r == 0 and c1 == 0
    h1 = np.zeros(D); h1[2:] = H[0]
    w2 = h1 - T_p - T_m
    g_w2 = float(np.max(G @ w2))
    b_w2 = float(np.max(B_9B @ w2))
    m2 = g_w2 - b_w2
    ok, updates, queries, pidx, mnbr, _ = paul_polar_cone_climber(U_9B, h1)
    assert g_w2 > -0.26 and b_w2 < -0.33 and m2 > 0.08
    assert ok and updates == 2 and queries == 3 and pidx >= len(B_9B)
    print(f"  EXACT Fraction Origin-MVEE KKT = (1, 1, 1); max non-shell Orig={orig_max:.5f} (<0.84), Aff_true={aff_true_max:.5f} (lift {aff_lift_max:.5f} <0.95)")
    print(f"  strict_safety: min(B.B)={min_bb:+.6f}, min(B.G)={min_bg:+.6f}, min(G.G)={min_gg:+.6f}")
    print(f"  neg_frac={neg_pairs}/{total_pairs} = {neg_frac:.7f} (>0.5178)")
    print(f"  HITS: -c={neg_c}, axes={ax}, ALL_real_mu={mu_r}, ALL_1step_contacts(lam in {{-1,0,1}})={c1}")
    print(f"  2-step crown escape h_1 - T_+ - T_-: G={g_w2:+.6f} (>-0.26) vs B={b_w2:+.6f} (<-0.33), margin={m2:+.5f}")
    print(f"  Label-free Climber: exposed={ok} ({updates} updates / {queries} queries, min_nbr={mnbr:+.5f})\n")

    # Wall 9C: Three-Layer Two-Crown Continuum Wall (floating-point numerical evidence on one eigh eigenbasis;
    # modifies Wall 9B crown guards from c_a=0.72 to c_a=0.73 when adding base-contact layer 3)
    print("=== 3. [WALL 9C] THREE-LAYER TWO-CROWN CONTINUUM WALL (d=256, R^258, |B|=1820, single eigh basis) ===")
    guards_9C = []
    for h, p in zip(H, (0.55, 0.56, 0.57)):
        qm = sqrt(1 - 0.61**2 - p**2)
        for t in (-1, 1):
            v = np.zeros(D); v[0] = 0.61; v[2:] = t * p * h - qm * z2
            guards_9C.append(v)
    for h, p in zip(H, (0.60, 0.605, 0.61)):
        qa = sqrt(1 - 0.73**2 - p**2)
        for sz in (-1, 1):
            for t in (-1, 1):
                v = np.zeros(D); v[0] = 0.73; v[1] = sz * qa; v[2:] = t * p * h
                guards_9C.append(v)
    q_bal = sqrt(1 - 0.73**2 - 0.58**2 - 0.14**2)
    for h in H:
        for t in (-1, 1):
            v = np.zeros(D); v[0] = 0.73; v[2:] = t * 0.58 * h + 0.14 * np.ones(d) / s + q_bal * z3
            guards_9C.append(v)
    for h in H:
        for i in range(d):
            ev = np.zeros(d); ev[i] = 1.0
            ep = ev - h[i] * h; ep /= np.linalg.norm(ep)
            zp = z3 - np.dot(z3, h) * h - np.dot(z3, ep) * ep; zp /= np.linalg.norm(zp)
            for t in (-1, 1):
                v = np.zeros(D); v[0] = 0.73; v[2:] = t * 0.58 * h - 0.14 * ep + q_bal * zp
                guards_9C.append(v)
    Guards_9C = np.array(guards_9C)
    B_9C = np.vstack([S_aff, D_vec, Guards_9C])
    U_9C = np.vstack([B_9C, G])
    counts_9C = np.r_[np.ones(len(S_aff)), [16000.0], np.ones(len(Guards_9C)), np.full(4, 20000.0)]

    min_bb, min_bg, min_gg = assert_strict_safety(B_9C, G, "Wall 9C")
    min_safe = min(min_bb, min_bg)
    neg_frac = float(counts_9C @ (U_9C @ U_9C.T < 0) @ counts_9C / counts_9C.sum()**2)
    orig_max = max(eval_mvee(v, mp)[0] for v in np.vstack([D_vec, Guards_9C, G]))
    aff_lift_max = max(eval_mvee(v, mp)[1] for v in np.vstack([D_vec, Guards_9C, G]))
    aff_true_max = max(eval_mvee(v, mp)[2] for v in np.vstack([D_vec, Guards_9C, G]))
    _, Q = np.linalg.eigh((U_9C.T * counts_9C) @ U_9C)
    mu = counts_9C @ U_9C / np.linalg.norm(counts_9C @ U_9C)
    BQ, GQ = B_9C @ Q, G @ Q
    BM, GM = B_9C @ mu, G @ mu
    BS, GS = B_9C @ S_aff.T, G @ S_aff.T
    neg_c = int(np.sum(np.max(-GS, axis=0) >= np.max(-BS, axis=0) - 1e-12))
    ax = 0; mu_r = 0; cont_hits = 0
    for ei in range(D):
        for sgn in (-1, 1):
            be, ge = sgn * BQ[:, ei], sgn * GQ[:, ei]
            if np.max(ge) >= np.max(be) - 1e-12: ax += 1
            if check_all_real_tilts_batch(be, ge, BM[:, None], GM[:, None])[0]: mu_r += 1
            cont_hits += int(np.sum(check_all_real_tilts_batch(be, ge, BS, GS)))
    ok, updates, queries, pidx, mnbr, _ = paul_polar_cone_climber(U_9C, h1)
    print(f"  strict_safety: min(B.B)={min_bb:+.6f}, min(B.G)={min_bg:+.6f}, min(G.G)={min_gg:+.6f}")
    print(f"  neg_frac={neg_frac:.6f} (>0.5016), Orig_max={orig_max:.5f}, Aff_true_max={aff_true_max:.5f} (lift {aff_lift_max:.5f})")
    print(f"  HITS (single eigh basis): -c={neg_c}, axes={ax}, ALL_real_mu={mu_r}, ALL_133644_CONTINUUM_1STEP_CONTACTS={cont_hits}")
    print(f"  Label-free Climber: exposed={ok} ({updates} updates / {queries} queries, min_nbr={mnbr:+.5f})\n")
    assert min_safe > 0.009 and neg_frac > 0.5016 and orig_max < 0.84 and aff_lift_max < 0.96 and aff_true_max < 0.96
    assert neg_c == 0 and ax == 0 and mu_r == 0 and cont_hits == 0
    assert ok and updates == 2 and queries == 3 and pidx >= len(B_9C)


def run_advance_9B_and_fence():
    print("=== 4. [ADVANCE 9B & FENCE 9] 15D HADAMARD SIMPLEX & R^4 UNIT-VECTOR g > alpha OBSTRUCTION ===")
    # 4a. Strictly-safe 15D Hadamard Simplex (k=15, g=0.24 < alpha=0.2507)
    H16 = np.array([[(-1)**((i & j).bit_count()) for j in range(16)] for i in range(16)], float)
    X15 = H16[:, 1:] / sqrt(15.0)
    g15 = 0.24; rg15 = sqrt(1 - g15**2)
    G15 = np.hstack([np.full((16, 1), g15), rg15 * X15])
    B15 = np.array([np.r_[sqrt(1 - 0.45**2), [t * 0.45 if k == j else 0.0 for k in range(15)]]
                    for j in range(15) for t in (-1, 1)])
    U15 = np.vstack([B15, G15])
    min_bb15, min_bg15, min_gg15 = assert_strict_safety(B15, G15, "15D Hadamard Simplex")
    h15 = np.zeros(16); h15[1] = 1.0
    ok15, upd15, q15, pidx15, mnbr15, _ = paul_polar_cone_climber(U15, h15)
    assert ok15 and upd15 == 1 and q15 == 2 and pidx15 >= len(B15)
    print(f"  15D Hadamard Simplex: strict_safety min(B.B)={min_bb15:+.4f}, min(B.G)={min_bg15:+.4f}, min(G.G)={min_gg15:+.5f}")
    print(f"    Label-free Climber (g=0.24 < alpha=0.2507): exposed={ok15} ({upd15} update / {q15} queries, min_nbr={mnbr15:+.5f})")

    # 4b. Explicit R^4 Unit-Vector Negative-Pair Cone Obstruction in the g > alpha Regime (g=0.30, alpha=0.12)
    g_f = F(3, 10); a_f = F(12, 100); cb_f = F(45, 100); pb_f = F(65, 100)
    qb2_f = 1 - cb_f**2 - pb_f**2        # 3/8
    r2_f = 1 - g_f**2 - a_f**2           # 2239/2500
    dot_gg = g_f**2 - a_f**2 - r2_f      # -41/50 = -0.82 < 0
    dot_bb = cb_f**2 - pb_f**2 + qb2_f   # +155/1000 > 0
    dot_bg_min = cb_f * g_f - pb_f * a_f # +57/1000 > 0
    dot_bm_w = -pb_f - pb_f * dot_bb     # -3003/4000 = -0.75075 < 0
    dist_b2 = 1 - pb_f**2                # 5775/10000
    dist_g2 = g_f**2 / (g_f**2 + a_f**2) # 25/29
    score_gp_w = a_f - pb_f * (cb_f * g_f + pb_f * a_f)   # -369/20000 = -0.01845 < 0
    score_gm_w = -a_f - pb_f * (cb_f * g_f - pb_f * a_f)  # -3141/20000 = -0.15705 < 0
    assert dot_gg == F(-41, 50) and dot_bb == F(155, 1000) and dot_bg_min == F(57, 1000)
    assert dot_bm_w == F(-3003, 4000) and dist_b2 < dist_g2
    assert score_gp_w == F(-369, 20000) and score_gm_w == F(-3141, 20000)

    # Also run strict-safety + label-free Polar-Cone Climber directly on the R^4 vectors!
    qb = sqrt(float(qb2_f)); r_val = sqrt(float(r2_f))
    B_f = np.array([[0.45, +0.65, qb, 0.0],
                    [0.45, -0.65, qb, 0.0]])
    G_f = np.array([[0.30, +0.12, 0.0, +r_val],
                    [0.30, -0.12, 0.0, -r_val]])
    U_f = np.vstack([B_f, G_f])
    assert_strict_safety(B_f, G_f, "Fence 9 (R^4)")
    ok_f, upd_f, q_f, _, _, _ = paul_polar_cone_climber(U_f, np.array([0.0, 1.0, 0.0, 0.0]))
    assert not ok_f and upd_f == 1
    print(f"  FENCE 9 (R^4 unit witness, g=0.30 > alpha=0.12): G+.G-={float(dot_gg):+.4f}<0, b+.b-={float(dot_bb):+.4f}>0, min(b.G)={float(dot_bg_min):+.4f}>0,")
    print(f"    b+.w=0, b-.w={float(dot_bm_w):+.5f}<0, ||w||^2={float(dist_b2):.4f} < g^2/(g^2+a^2)={float(dist_g2):.4f},")
    print(f"    <G+, w>={float(score_gp_w):+.5f}<0, <G-, w>={float(score_gm_w):+.5f}<0; Label-free Climber stalls (exposed={ok_f})!")


if __name__ == "__main__":
    t0 = time.perf_counter()
    run_wall_9A()
    run_wall_9B_and_9C()
    run_advance_9B_and_fence()
    print(f"\nALL TRACK 9 ASSERTIONS PASSED in {time.perf_counter() - t0:.2f}s!")
