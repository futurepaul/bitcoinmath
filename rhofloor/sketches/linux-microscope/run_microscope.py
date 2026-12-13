#!/usr/bin/env python3
"""
Wave 24 Lane 2 — 32-Core Linux Spectral & GLV Microscope (Sketch 16)
====================================================================
Reproducible, zero-external-dependency (Python 3 + NumPy only) empirical suite
running Experiments 1 & 2 on a clean scaling ladder of genuine Bitcoin-shaped
curves y^2 = x^3 + 7 (mod p), p = 1 (mod 3), prime order n != p, genuine GLV:
  b in {8, 10, 12, 14, 16} (p just above 2^b, zero wrap-around, up to N = 65,536).

Experiment 1 — Valid-Only Masked FKLMS Spectral Scaling on lsb(k) vs. Anomalous n = p:
  - Matches MurogaThrThrFloor.partial_valid_only_thrOfThr_floor & bounty_lsb_xlo_xhi_opNorm.
  - Compares secp lsb(k) (valid-only masked M_V), secp validX (total +-1),
    matched real anomalous curve E_anom (n = p on the EXACT SAME prime p!) in BOTH
    raw affine x AND exact Smart p-adic lift coordinate phi(P) in Z/pZ (full & 50% y_even mask),
    single-clock affine circle (full & 50% masked), and Haar-random permutation controls (8 seeds).
  - Measures exact ||M_V||_op, MP edge ratio, FKLMS signRank floor |V|/(||M_V||_op * sqrt(XY)),
    Gershgorin max off-diagonal |G(v1, v2)| vs sqrt(p), and log-log power laws across
    square (b/2, b/2), unbalanced (3b/4, b/4), and (b-3, 3) splits.

Experiment 2 — Paul's x*lambda GLV Cross-Room Collusion Expander Test at k = b/2:
  - Slices x dead-center at k = b/2 (R = 2^(b/2) rooms), BOTH LSB pasta strips (x mod R)
    AND MSB prefix intervals (floor(x / R) on x < 2^b, plus exact-partition floor(x*R/p)).
  - Builds R x R cross-room collusion adjacency matrices for:
      * GLV x*lambda (valid curve points, plus all-F_p x -> beta*x diagnostic),
      * +s*G elliptic-curve shifts (s = 1, 2, 3),
      * Combined GLV + (+1*G) union graph,
      * Haar-random 3-cycle control (8 seeds),
      * Smart anomalous n = p (+1*G in phi(P) coordinate) single-clock collapse control.
  - Measures exact 3-distinct-room GLV triple fractions, exact normalized second eigenvalue
    mu_2(D^{-1/2} S D^{-1/2}) and lambda_2 / d_eff vs the Ramanujan bound 2*sqrt(d-1)/d.

Resource hygiene: strictly caps BLAS/OpenMP threads to 16 and stays well under 256 MB RAM.
"""

import os

os.environ.setdefault("OMP_NUM_THREADS", "16")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "16")
os.environ.setdefault("MKL_NUM_THREADS", "16")

import math
import time
import json
import argparse
import numpy as np


# ---------------------------------------------------------------------------
# Number-theoretic & elliptic-curve primitives over F_p and Z/p^2Z
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def curve_order_exact(p: int, a: int, c: int) -> int:
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + c) % p
        if rhs == 0:
            continue
        r = pow(rhs, (p - 1) // 2, p)
        s += 1 if r == 1 else -1
    return p + 1 + s


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_curve_table(p: int, a: int, c: int, n: int):
    """
    Pick canonical generator G (smallest x >= 1 with even y), walk k = 1..n-1,
    verify exact order n, and return:
      - G
      - pts_by_k: list of length n where pts_by_k[k] = (x, y) for k*G (pts_by_k[0] = None)
      - k_by_pt: dict (x, y) -> k
      - valid_x_even_k: np.ndarray(p, dtype=np.int64) giving k of (x, y_even) or -1 if x invalid
      - valid_x_mask: np.ndarray(p, dtype=bool)
    """
    G = None
    for x in range(1, p):
        rhs = (x * x * x + a * x + c) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y % 2 == 1:
                y = p - y
            G = (x, y)
            break
    assert G is not None

    pts_by_k = [None] * n
    k_by_pt = {}
    valid_x_even_k = np.full(p, -1, dtype=np.int64)
    valid_x_mask = np.zeros(p, dtype=bool)

    cur = G
    for k in range(1, n):
        assert cur is not None, f"Generator hit O early at k={k} < n={n}"
        pts_by_k[k] = cur
        k_by_pt[cur] = k
        x, y = cur
        valid_x_mask[x] = True
        if y % 2 == 0:
            valid_x_even_k[x] = k
        cur = ec_add(cur, G, a, p)
    assert cur is None, f"n*G != O for p={p}, a={a}, c={c}, n={n}"
    assert len(k_by_pt) == n - 1
    assert int(valid_x_mask.sum()) == (n - 1) // 2
    return G, pts_by_k, k_by_pt, valid_x_even_k, valid_x_mask


# ---------------------------------------------------------------------------
# Exact Bosma-Lenstra / Smart p-adic lift over Z / p^2 Z
# ---------------------------------------------------------------------------

def inv_mod_p2(val: int, p: int, p2: int) -> int:
    val %= p2
    assert val % p != 0
    v0 = pow(val % p, -1, p)
    return (v0 * (2 - val * v0)) % p2


def normalize_p2(X: int, Y: int, Z: int, p: int, p2: int):
    X %= p2
    Y %= p2
    Z %= p2
    if Z % p != 0:
        zi = inv_mod_p2(Z, p, p2)
        return ((X * zi) % p2, (Y * zi) % p2, 1)
    yi = inv_mod_p2(Y, p, p2)
    nx = (X * yi) % p2
    nz = (Z * yi) % p2
    assert nx % p == 0 and nz == 0
    return (nx, 1, 0)


def ec_add_p2(P1, P2, a: int, b_lift: int, p: int, p2: int):
    """Exact complete projective Bosma-Lenstra / Renes-Costello-Batina addition mod p^2."""
    x1, y1, z1 = P1
    x2, y2, z2 = P2
    b3 = (3 * b_lift) % p2
    t0 = (x1 * x2) % p2
    t1 = (y1 * y2) % p2
    t2 = (z1 * z2) % p2
    t3 = (x1 * y2 + x2 * y1) % p2
    t4 = (y1 * z2 + y2 * z1) % p2
    t5 = (x1 * z2 + x2 * z1) % p2

    a_t5 = (a * t5) % p2
    b3_t2 = (b3 * t2) % p2
    u_minus = (t1 - a_t5 - b3_t2) % p2
    u_plus = (t1 + a_t5 + b3_t2) % p2

    a_sq = (a * a) % p2
    v = (a * t0 + b3 * t5 - a_sq * t2) % p2
    w = (3 * t0 + a * t2) % p2

    x3 = (t3 * u_minus - t4 * v) % p2
    y3 = (w * v + u_plus * u_minus) % p2
    z3 = (t4 * u_plus + t3 * w) % p2
    return normalize_p2(x3, y3, z3, p, p2)


def ec_smul_p2(k: int, base, a: int, b_lift: int, p: int, p2: int):
    acc = (0, 1, 0)
    cur = base
    while k > 0:
        if k & 1:
            acc = ec_add_p2(acc, cur, a, b_lift, p, p2)
        cur = ec_add_p2(cur, cur, a, b_lift, p, p2)
        k >>= 1
    return acc


def hensel_lift_p2(x: int, y: int, a: int, b_lift: int, p: int, p2: int):
    rhs = (x * x * x + a * x + b_lift) % p2
    diff = (rhs - y * y) % p2
    assert diff % p == 0
    d = (diff // p) % p
    k = (d * pow((2 * y) % p, -1, p)) % p
    y_tilde = (y + k * p) % p2
    assert (y_tilde * y_tilde - rhs) % p2 == 0
    return (x % p2, y_tilde, 1)


def smart_phi_single(pt, a: int, b_lift: int, p: int, p2: int) -> int:
    x, y = pt
    lifted = hensel_lift_p2(x, y, a, b_lift, p, p2)
    q = ec_smul_p2(p, lifted, a, b_lift, p, p2)
    X, Y, Z = q
    assert Z % p == 0 and Y % p != 0
    ratio = ((-X) * inv_mod_p2(Y, p, p2)) % p2
    assert ratio % p == 0
    return (ratio // p) % p


def build_and_verify_smart_lift(p: int, a: int, c: int, G, pts_by_k):
    """
    Find a non-canonical lift b_lift = c + shift * p (mod p^2) with phi(G) != 0,
    verify exact Smart p-adic homomorphism phi(k*G) == k*phi(G) (mod p) via direct
    Z/p^2Z Hensel lift + p*P_tilde on ALL points for p <= 5000 and on 512 sampled
    points (including 1..64 and pseudo-random k) for larger p!
    Returns (b_lift, phi_G, phi_by_k, k_by_phi, verified_count).
    """
    p2 = p * p
    b_lift = None
    phi_G = 0
    for shift in range(0, 10):
        cand_b = (c + shift * p) % p2
        pg = smart_phi_single(G, a, cand_b, p, p2)
        if pg != 0:
            b_lift = cand_b
            phi_G = pg
            break
    assert b_lift is not None and phi_G != 0

    # Verify Smart homomorphism directly in Z/p^2Z
    if p <= 5000:
        check_ks = list(range(1, p))
    else:
        rng = np.random.default_rng(202600 + p)
        sample = rng.choice(np.arange(65, p), size=512, replace=False).tolist()
        check_ks = list(range(1, 65)) + sample

    for k in check_ks:
        got = smart_phi_single(pts_by_k[k], a, b_lift, p, p2)
        exp = (k * phi_G) % p
        assert got == exp, f"Smart lift mismatch at p={p}, k={k}: got={got}, exp={exp}"

    # Construct exact full lookup arrays using verified isomorphism phi(k*G) = k*phi(G) mod p
    phi_by_k = np.zeros(p, dtype=np.int64)
    k_by_phi = np.zeros(p, dtype=np.int64)
    phi_G_inv = pow(phi_G, -1, p)
    for k in range(1, p):
        z = (k * phi_G) % p
        phi_by_k[k] = z
        k_by_phi[z] = k
    # Sanity cross-check k_by_phi[z] == (z * phi_G_inv) % p
    for z in range(1, p):
        assert k_by_phi[z] == (z * phi_G_inv) % p
    return b_lift, phi_G, phi_by_k, k_by_phi, len(check_ks)


# ---------------------------------------------------------------------------
# Curve ladder discovery (b in {8, 10, 12, 14, 16}, p > 2^b, zero wrap-around)
# ---------------------------------------------------------------------------

def find_anomalous_for_prime(p: int):
    for a in range(0, 50):
        for c in range(1, p):
            if (4 * a * a * a + 27 * c * c) % p == 0:
                continue
            pt = None
            for x in range(1, 50):
                rhs = (x * x * x + a * x + c) % p
                if rhs != 0 and legendre(rhs, p) == 1:
                    y = tonelli_shanks(rhs, p)
                    pt = (x, y)
                    break
            if pt is None:
                continue
            if ec_mul(p, pt, a, p) is None:
                if curve_order_exact(p, a, c) == p:
                    return (a, c)
    raise RuntimeError(f"No anomalous curve found for p={p}")


def discover_ladder(bits_list):
    ladder = []
    for b in bits_list:
        p = (1 << b) + 1
        while True:
            if p % 3 == 1 and is_prime(p):
                n = curve_order_exact(p, 0, 7)
                if n != p and is_prime(n):
                    beta = None
                    for g in range(2, p):
                        cand = pow(g, (p - 1) // 3, p)
                        if cand != 1:
                            beta = cand
                            break
                    assert beta is not None and (beta * beta + beta + 1) % p == 0
                    G, pts_by_k, k_by_pt, valid_x_even_k, valid_x_mask = enumerate_curve_table(
                        p, 0, 7, n
                    )
                    # Determine exact GLV eigenvalue lambda in F_n: lam * G = (beta * Gx, Gy)
                    glv_G = ((beta * G[0]) % p, G[1])
                    lam = k_by_pt[glv_G]
                    assert (lam * lam + lam + 1) % n == 0
                    # Verify lambda * P == (beta * x, y) on EVERY curve point!
                    for k in range(1, n):
                        x, y = pts_by_k[k]
                        lk = (lam * k) % n
                        assert pts_by_k[lk] == ((beta * x) % p, y)

                    # Find matched real anomalous curve on the EXACT SAME prime p
                    a_anom, c_anom = find_anomalous_for_prime(p)
                    Ga, apts_by_k, ak_by_pt, avalid_x_even_k, avalid_x_mask = enumerate_curve_table(
                        p, a_anom, c_anom, p
                    )
                    b_lift, phi_G, phi_by_k, k_by_phi, smart_ver = build_and_verify_smart_lift(
                        p, a_anom, c_anom, Ga, apts_by_k
                    )

                    ladder.append({
                        "b": b,
                        "N": 1 << b,
                        "p": p,
                        "delta_p": p - (1 << b),
                        "n": n,
                        "beta": beta,
                        "lam": lam,
                        "G": G,
                        "pts_by_k": pts_by_k,
                        "k_by_pt": k_by_pt,
                        "valid_x_even_k": valid_x_even_k,
                        "valid_x_mask": valid_x_mask,
                        "anom_a": a_anom,
                        "anom_c": c_anom,
                        "anom_G": Ga,
                        "anom_pts_by_k": apts_by_k,
                        "anom_valid_x_even_k": avalid_x_even_k,
                        "anom_valid_x_mask": avalid_x_mask,
                        "smart_b_lift": b_lift,
                        "smart_phi_G": phi_G,
                        "smart_phi_by_k": phi_by_k,
                        "smart_k_by_phi": k_by_phi,
                        "smart_verified_pts": smart_ver,
                    })
                    break
            p += 2
    return ladder


# ---------------------------------------------------------------------------
# Experiment 1 — Exact Valid-Only Masked FKLMS Spectral Scaling
# ---------------------------------------------------------------------------

def stair_const(m: int) -> float:
    r = np.arange(m, dtype=np.float64)
    return float(np.sum(1.0 / np.sin((2.0 * r + 1.0) * np.pi / (2.0 * m))) / m)


def analyze_matrix(M: np.ndarray, p: int):
    """
    M has shape (X, Y) where X = 2^a >= Y = 2^c (u in 0..X-1 along rows, v in 0..Y-1 along cols,
    representing x = u + 2^a * v, matching SingleKeyForsterTC0Floor / MurogaThrThrFloor!).
    Entries of M are in {-1, 0, +1}.
    """
    X, Y = M.shape
    assert X >= Y
    V_card = int(np.count_nonzero(M))
    rho = V_card / float(X * Y)
    sqrt_xy = math.sqrt(X * Y)

    # Exact singular values via LAPACK SVD
    svals = np.linalg.svd(M, compute_uv=False)
    op_norm = float(svals[0])

    # Marchenko-Pastur edge reference for i.i.d. zero-mean entries of variance rho
    mp_edge = math.sqrt(rho) * (math.sqrt(X) + math.sqrt(Y))
    mp_ratio = op_norm / mp_edge if mp_edge > 0 else 0.0

    # FKLMS effective signRank / inverse-margin lower bound: |V| / (||M_V||_op * sqrt(XY))
    r_fklms = V_card / (op_norm * sqrt_xy) if op_norm > 0 else 0.0
    sign_rank_lb = math.ceil(r_fklms)

    # Exact bias & FKLMS unbounded-weight THR_W o LTF bound (using smaller side Y)
    bias_abs = abs(float(np.sum(M)))
    sc = stair_const(Y)
    denom_bias = bias_abs + sc * op_norm * sqrt_xy
    w_fklms_bias = (V_card + bias_abs) / denom_bias if denom_bias > 0 else 0.0
    w_fklms_pure = V_card / ((sc + 1.0) * op_norm * sqrt_xy) if op_norm > 0 else 0.0

    # Exact Gram matrix G = M^T M (size Y x Y, inner products along long axis X = 2^a)
    G = M.T @ M
    G_abs = np.abs(G)
    G_off = G_abs.copy()
    np.fill_diagonal(G_off, 0.0)
    max_offdiag = float(np.max(G_off)) if Y > 1 else 0.0
    gersh_bound = math.sqrt(float(np.max(np.sum(G_abs, axis=1))))

    return {
        "X": X,
        "Y": Y,
        "V_card": V_card,
        "rho": rho,
        "op_norm": op_norm,
        "mp_edge": mp_edge,
        "mp_ratio": mp_ratio,
        "op_over_sqrtX": op_norm / math.sqrt(X),
        "r_fklms": r_fklms,
        "sign_rank_lb": sign_rank_lb,
        "bias_abs": bias_abs,
        "w_fklms_bias": w_fklms_bias,
        "w_fklms_pure": w_fklms_pure,
        "max_offdiag": max_offdiag,
        "max_offdiag_over_sqrt_p": max_offdiag / math.sqrt(p),
        "max_offdiag_over_sqrt_rhoX": max_offdiag / math.sqrt(max(rho * X, 1e-12)),
        "gersh_bound": gersh_bound,
        "gersh_over_sqrtX": gersh_bound / math.sqrt(X),
    }


def vec_to_matrix(vec: np.ndarray, a_bits: int, c_bits: int) -> np.ndarray:
    """
    Reshape length-2^(a+c) vector indexed by x = u + 2^a * v into matrix M[u, v] of shape (2^a, 2^c).
    Note: in C-order reshape((2^c, 2^a)), element [v, u] is vec[v * 2^a + u] = vec[u + 2^a * v],
    so .T has shape (2^a, 2^c) with M[u, v] = vec[u + 2^a * v].
    """
    X = 1 << a_bits
    Y = 1 << c_bits
    assert vec.shape[0] == X * Y
    return vec.reshape((Y, X)).T.astype(np.float64, copy=False)


def build_exp1_vectors(entry):
    b = entry["b"]
    N = entry["N"]
    p = entry["p"]

    # 1. secp_lsb_masked: boolSign(k % 2 == 1) on valid x (y_even), 0 on invalid x
    k_secp = entry["valid_x_even_k"][:N]
    secp_lsb = np.zeros(N, dtype=np.float64)
    v_secp = k_secp >= 0
    secp_lsb[v_secp] = np.where((k_secp[v_secp] & 1) == 1, -1.0, 1.0)

    # 2. secp_validX: total +-1 on all 2^b (boolSign(isValidSecpXBool(x)))
    secp_validx = np.where(v_secp, -1.0, 1.0)

    # 3. anom_raw_x_masked: real anomalous curve E_anom (n = p) in RAW affine x (y_even)
    k_anom = entry["anom_valid_x_even_k"][:N]
    anom_raw_x = np.zeros(N, dtype=np.float64)
    v_anom = k_anom >= 0
    anom_raw_x[v_anom] = np.where((k_anom[v_anom] & 1) == 1, -1.0, 1.0)

    # 4. anom_smart_full: exact Smart p-adic lift coordinate z = phi(P) in {1..N-1}, z=0 masked
    k_by_phi = entry["smart_k_by_phi"][:N]
    anom_smart_full = np.zeros(N, dtype=np.float64)
    anom_smart_full[1:] = np.where((k_by_phi[1:] & 1) == 1, -1.0, 1.0)

    # 5. anom_smart_yeven: exact Smart coordinate z = phi(P) masked to ONLY y(P) % 2 == 0 (~50% valid!)
    anom_smart_yeven = np.zeros(N, dtype=np.float64)
    apts = entry["anom_pts_by_k"]
    for z in range(1, N):
        kz = int(k_by_phi[z])
        _, y = apts[kz]
        if y % 2 == 0:
            anom_smart_yeven[z] = -1.0 if (kz & 1) == 1 else 1.0

    # 6. single_clock_full & single_clock_masked50: k = (mul * x + off) mod p
    # Choose non-trivial golden-ratio multiplier coprime to p
    mul = int(round(p * 0.6180339887498949)) | 1
    while math.gcd(mul, p) != 1:
        mul += 2
    off = 7 % p
    xs = np.arange(N, dtype=np.int64)
    sc_k = (mul * xs + off) % p
    single_clock_full = np.where((sc_k & 1) == 1, -1.0, 1.0)
    single_clock_masked = np.zeros(N, dtype=np.float64)
    single_clock_masked[v_secp] = single_clock_full[v_secp]

    # 7. Haar-random permutation controls (8 seeds on exact secp valid mask V, and 8 seeds total +-1)
    rng = np.random.default_rng(160000 + b)
    haar_masked_list = []
    haar_total_list = []
    n_valid = int(np.sum(v_secp))
    # Exact balanced +-1 multiset matching secp's valid count
    base_signs_v = np.ones(n_valid, dtype=np.float64)
    base_signs_v[: n_valid // 2] = -1.0
    base_signs_all = np.ones(N, dtype=np.float64)
    base_signs_all[: N // 2] = -1.0
    for _ in range(8):
        perm_v = rng.permutation(base_signs_v)
        hv = np.zeros(N, dtype=np.float64)
        hv[v_secp] = perm_v
        haar_masked_list.append(hv)
        haar_total_list.append(rng.permutation(base_signs_all))

    return {
        "secp_lsb_masked": secp_lsb,
        "secp_validX": secp_validx,
        "anom_raw_x_masked": anom_raw_x,
        "anom_smart_full": anom_smart_full,
        "anom_smart_yeven": anom_smart_yeven,
        "single_clock_full": single_clock_full,
        "single_clock_masked50": single_clock_masked,
        "haar_masked_list": haar_masked_list,
        "haar_total_list": haar_total_list,
    }


def splits_for_b(b: int):
    # Square (b/2, b/2), unbalanced ~(3b/4, b/4), and unbalanced (b-3, 3)
    c_q = (b + 1) // 4 if b != 10 else 2  # b=8:(6,2), b=10:(8,2), b=12:(9,3), b=14:(10,4), b=16:(12,4)
    if b == 14:
        c_q = 4
    a_q = b - c_q
    return [
        ("square", b // 2, b // 2),
        ("3b/4", a_q, c_q),
        ("b-3", b - 3, 3),
    ]


def fit_power_law(xs, ys):
    lx = np.log(np.asarray(xs, dtype=np.float64))
    ly = np.log(np.asarray(ys, dtype=np.float64))
    alpha, log_c = np.polyfit(lx, ly, 1)
    pred = alpha * lx + log_c
    ss_res = float(np.sum((ly - pred) ** 2))
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 1e-18 else 1.0
    return float(alpha), float(math.exp(log_c)), r2


def run_experiment_1(ladder):
    results = {}
    sqrt2_check_max_err = 0.0

    for entry in ladder:
        b = entry["b"]
        p = entry["p"]
        vecs = build_exp1_vectors(entry)
        results[b] = {}

        # Verify exact sqrt(2) invariance between y_even slice and full (b+1)-bit compressed (x, y_par)
        M_sq_even = vec_to_matrix(vecs["secp_lsb_masked"], b // 2, b // 2)
        M_sq_full = np.hstack([M_sq_even, -M_sq_even])  # y_par added as 1 col bit -> (2^(b/2) x 2^(b/2+1))
        op_even = float(np.linalg.svd(M_sq_even, compute_uv=False)[0])
        op_full = float(np.linalg.svd(M_sq_full, compute_uv=False)[0])
        err = abs(op_full / (math.sqrt(2.0) * op_even) - 1.0)
        sqrt2_check_max_err = max(sqrt2_check_max_err, err)
        assert err < 1e-12

        for split_name, a_bits, c_bits in splits_for_b(b):
            s_res = {}
            for fam in [
                "secp_lsb_masked",
                "secp_validX",
                "anom_raw_x_masked",
                "anom_smart_full",
                "anom_smart_yeven",
                "single_clock_full",
                "single_clock_masked50",
            ]:
                M = vec_to_matrix(vecs[fam], a_bits, c_bits)
                s_res[fam] = analyze_matrix(M, p)

            # Haar-random averages (8 seeds)
            for hkey, hlist in [
                ("haar_masked", vecs["haar_masked_list"]),
                ("haar_total", vecs["haar_total_list"]),
            ]:
                ms = [analyze_matrix(vec_to_matrix(hv, a_bits, c_bits), p) for hv in hlist]
                avg = {}
                for k in ms[0]:
                    vals = [m[k] for m in ms]
                    avg[k] = float(np.mean(vals))
                avg["op_norm_std"] = float(np.std([m["op_norm"] for m in ms]))
                avg["r_fklms_std"] = float(np.std([m["r_fklms"] for m in ms]))
                s_res[hkey] = avg

            results[b][split_name] = {
                "a_bits": a_bits,
                "c_bits": c_bits,
                "families": s_res,
            }

    # Power-law fits across b in {8, 10, 12, 14, 16}
    bs = [e["b"] for e in ladder]
    Ns = [e["N"] for e in ladder]
    Ss = [1 << (b // 2) for b in bs]
    fits = {}
    for split_name in ["square", "3b/4", "b-3"]:
        fits[split_name] = {}
        for fam in [
            "secp_lsb_masked",
            "haar_masked",
            "secp_validX",
            "haar_total",
            "anom_raw_x_masked",
            "anom_smart_full",
            "anom_smart_yeven",
            "single_clock_full",
            "single_clock_masked50",
        ]:
            ops = [results[b][split_name]["families"][fam]["op_norm"] for b in bs]
            rfs = [results[b][split_name]["families"][fam]["r_fklms"] for b in bs]
            aN, cN, r2N = fit_power_law(Ns, ops)
            aS, cS, r2S = fit_power_law(Ss, ops)
            gN, crN, r2r = fit_power_law(Ns, rfs)
            gS, crS, _ = fit_power_law(Ss, rfs)
            fits[split_name][fam] = {
                "alpha_N": aN,
                "C_N": cN,
                "R2_op": r2N,
                "alpha_S": aS,
                "C_S": cS,
                "gamma_N_signRank": gN,
                "gamma_S_signRank": gS,
                "R2_signRank": r2r,
            }

    return results, fits, sqrt2_check_max_err


# ---------------------------------------------------------------------------
# Experiment 2 — Paul's x*lambda GLV Cross-Room Collusion Expander Test (k = b/2)
# ---------------------------------------------------------------------------

def expander_metrics(S: np.ndarray):
    """
    Given a symmetric nonnegative R x R multigraph adjacency matrix S (with possible self-loops):
      - d_avg = mean row degree
      - lam2_over_d = second largest |eigenvalue(S)| / d_avg
      - lam2_over_lam1 = second largest |eigenvalue(S)| / largest eigenvalue(S)
      - mu2_norm = exact normalized second eigenvalue max(|mu_2|, |mu_R|) of D^{-1/2} S D^{-1/2}
                   (where mu_1 = 1.0 identically for any connected positive-degree graph!)
      - ramanujan_bound = 2 * sqrt(max(d_avg - 1, 0)) / d_avg
      - cross_room_frac = 1 - tr(S) / sum(S)
    """
    R = S.shape[0]
    assert np.allclose(S, S.T, atol=1e-12), "Adjacency matrix must be symmetric!"
    deg = np.sum(S, axis=1)
    d_avg = float(np.mean(deg))
    d_min = float(np.min(deg))
    d_max = float(np.max(deg))
    total_w = float(np.sum(deg))
    cross_frac = 1.0 - float(np.trace(S)) / total_w if total_w > 0 else 0.0

    # Raw symmetric eigenvalues
    eigs = np.linalg.eigvalsh(S)
    idx_desc = np.argsort(np.abs(eigs))[::-1]
    lam1 = float(abs(eigs[idx_desc[0]]))
    lam2 = float(abs(eigs[idx_desc[1]]))
    lam2_over_d = lam2 / d_avg if d_avg > 0 else 0.0
    lam2_over_lam1 = lam2 / lam1 if lam1 > 0 else 0.0

    # Normalized adjacency D^{-1/2} S D^{-1/2} (robust to slight room-size fluctuations)
    inv_sqrt_d = np.where(deg > 0, 1.0 / np.sqrt(np.maximum(deg, 1e-30)), 0.0)
    S_norm = (S * inv_sqrt_d[:, None]) * inv_sqrt_d[None, :]
    neigs = np.linalg.eigvalsh(S_norm)
    n_idx = np.argsort(np.abs(neigs))[::-1]
    mu1 = float(abs(neigs[n_idx[0]]))
    mu2 = float(abs(neigs[n_idx[1]]))

    ram = 2.0 * math.sqrt(max(d_avg - 1.0, 0.0)) / d_avg if d_avg > 0 else 0.0
    return {
        "R": R,
        "d_avg": d_avg,
        "d_min": d_min,
        "d_max": d_max,
        "lam1": lam1,
        "lam2": lam2,
        "lam2_over_d": lam2_over_d,
        "lam2_over_lam1": lam2_over_lam1,
        "mu1_norm": mu1,
        "mu2_norm": mu2,
        "ramanujan_d": ram,
        "mu2_over_ram": mu2 / ram if ram > 0 else 0.0,
        "lam2d_over_ram": lam2_over_d / ram if ram > 0 else 0.0,
        "cross_room_frac": cross_frac,
    }


def room_map_for_slicing(xs: np.ndarray, R: int, p: int, slicing: str):
    if slicing == "LSB":
        return xs % R, np.ones(len(xs), dtype=bool)
    elif slicing == "MSB_trunc":
        # Exact floor(x / 2^(b/2)) on 0 <= x < 2^b = R^2
        valid = xs < (R * R)
        rooms = np.where(valid, xs // R, -1)
        return rooms, valid
    elif slicing == "MSB_eq":
        # Exact R-way partition of [0, p) into equal-width prefix intervals floor(x * R / p)
        return (xs * R) // p, np.ones(len(xs), dtype=bool)
    else:
        raise ValueError(slicing)


def run_experiment_2(ladder):
    exp2 = {}
    for entry in ladder:
        b = entry["b"]
        R = 1 << (b // 2)
        p = entry["p"]
        n = entry["n"]
        beta = entry["beta"]
        pts_by_k = entry["pts_by_k"]
        valid_x = np.nonzero(entry["valid_x_mask"])[0].astype(np.int64)
        exp2[b] = {"R": R, "p": p, "n": n, "beta": beta, "slicings": {}}

        for slicing in ["LSB", "MSB_trunc", "MSB_eq"]:
            # Map every x in [0, p) to its room
            all_x = np.arange(p, dtype=np.int64)
            room_of_x, in_dom = room_map_for_slicing(all_x, R, p, slicing)

            # 1. GLV x*lambda on valid curve points
            # Note: A_glv_pts = 2 * A_glv_x because (x, y) and (x, -y) share identical x!
            # We track A_glv_x (distinct x-transitions, genuine non-duplicated degree d_eff ~ R)
            # AND confirm S_glv_pts = 2 * S_glv_x has identical spectral ratio lambda_2 / d!
            A_glv_x = np.zeros((R, R), dtype=np.float64)
            for x in valid_x:
                x = int(x)
                bx = (beta * x) % p
                if in_dom[x] and in_dom[bx]:
                    A_glv_x[int(room_of_x[x]), int(room_of_x[bx])] += 1.0
            S_glv_x = A_glv_x + A_glv_x.T
            S_glv_pts = 2.0 * S_glv_x

            m_glv_x = expander_metrics(S_glv_x)
            m_glv_pts = expander_metrics(S_glv_pts)
            assert abs(m_glv_x["mu2_norm"] - m_glv_pts["mu2_norm"]) < 1e-12
            assert abs(m_glv_x["lam2_over_d"] - m_glv_pts["lam2_over_d"]) < 1e-12

            # Exact GLV triple distinct-room statistics over all non-zero valid x-triples {x, bx, b^2 x}
            seen = set()
            triples_total = 0
            triples_3 = 0
            triples_2 = 0
            triples_1 = 0
            for x in valid_x:
                x = int(x)
                if x == 0 or x in seen:
                    continue
                x1 = (beta * x) % p
                x2 = (beta * x1) % p
                seen.add(x)
                seen.add(x1)
                seen.add(x2)
                if in_dom[x] and in_dom[x1] and in_dom[x2]:
                    triples_total += 1
                    n_dist = len({int(room_of_x[x]), int(room_of_x[x1]), int(room_of_x[x2])})
                    if n_dist == 3:
                        triples_3 += 1
                    elif n_dist == 2:
                        triples_2 += 1
                    else:
                        triples_1 += 1
            pred_3 = (1.0 - 1.0 / R) * (1.0 - 2.0 / R)

            # 2. Pure all-F_p x -> beta*x (ignoring curve membership) to disentangle lattice vs Legendre
            A_glv_all = np.zeros((R, R), dtype=np.float64)
            for x in range(p):
                bx = (beta * x) % p
                if in_dom[x] and in_dom[bx]:
                    A_glv_all[int(room_of_x[x]), int(room_of_x[bx])] += 1.0
            m_glv_all = expander_metrics(A_glv_all + A_glv_all.T)

            # 3. Elliptic-curve +s*G shift collusion graphs (s = 1, 2, 3)
            # Recall our exact symmetry theorem: P -> -(P + sG) implies A_{+sG} == A_{+sG}^T!
            shift_metrics = {}
            A_shift1 = None
            for s in [1, 2, 3]:
                A_s = np.zeros((R, R), dtype=np.float64)
                for k in range(1, n):
                    k2 = (k + s) % n
                    if k2 == 0:
                        continue
                    x1 = pts_by_k[k][0]
                    x2 = pts_by_k[k2][0]
                    if in_dom[x1] and in_dom[x2]:
                        A_s[int(room_of_x[x1]), int(room_of_x[x2])] += 1.0
                # Verify exact automatic symmetry A_{+sG} == A_{+sG}^T!
                assert np.array_equal(A_s, A_s.T), f"A_+{s}G failed symmetry check!"
                shift_metrics[f"+{s}G"] = expander_metrics(A_s)
                if s == 1:
                    A_shift1 = A_s

            # 4. Combined GLV + (+1*G) union expander
            m_union = expander_metrics(S_glv_x + A_shift1)

            # 5. Control B: Haar-random 3-cycle permutation on the EXACT same valid x set (8 seeds)
            rng = np.random.default_rng(260000 + b * 10 + (0 if slicing == "LSB" else 1 if slicing == "MSB_trunc" else 2))
            vx_nz = [int(x) for x in valid_x if x != 0]
            # Make length a multiple of 3 (already is since valid_x\{0} partitions into GLV triples!)
            assert len(vx_nz) % 3 == 0
            haar_mu2s, haar_lam2ds, haar_3fracs = [], [], []
            for _ in range(8):
                perm = rng.permutation(vx_nz)
                A_h = np.zeros((R, R), dtype=np.float64)
                t_tot, t_3 = 0, 0
                for idx in range(0, len(perm), 3):
                    a0, a1, a2 = int(perm[idx]), int(perm[idx + 1]), int(perm[idx + 2])
                    for u, v in ((a0, a1), (a1, a2), (a2, a0)):
                        if in_dom[u] and in_dom[v]:
                            A_h[int(room_of_x[u]), int(room_of_x[v])] += 1.0
                    if in_dom[a0] and in_dom[a1] and in_dom[a2]:
                        t_tot += 1
                        if len({int(room_of_x[a0]), int(room_of_x[a1]), int(room_of_x[a2])}) == 3:
                            t_3 += 1
                mh = expander_metrics(A_h + A_h.T)
                haar_mu2s.append(mh["mu2_norm"])
                haar_lam2ds.append(mh["lam2_over_d"])
                haar_3fracs.append(t_3 / t_tot if t_tot > 0 else 0.0)
            m_haar = {
                "mu2_norm": float(np.mean(haar_mu2s)),
                "mu2_std": float(np.std(haar_mu2s)),
                "lam2_over_d": float(np.mean(haar_lam2ds)),
                "frac_3_distinct": float(np.mean(haar_3fracs)),
                "ramanujan_d": m_glv_x["ramanujan_d"],
                "mu2_over_ram": float(np.mean(haar_mu2s)) / m_glv_x["ramanujan_d"],
            }

            # 6. Control A: Smart anomalous n = p (+1*G in Smart p-adic coordinate z -> (z + phi_G) mod p)
            # Plus canonical normalized Smart coordinate z -> (z + 1) mod p
            phi_G = entry["smart_phi_G"]
            A_smart_shift = np.zeros((R, R), dtype=np.float64)
            A_sc_unit = np.zeros((R, R), dtype=np.float64)
            for z in range(1, p):
                z2 = (z + phi_G) % p
                if z2 != 0 and in_dom[z] and in_dom[z2]:
                    A_smart_shift[int(room_of_x[z]), int(room_of_x[z2])] += 1.0
                z1 = (z + 1) % p
                if z1 != 0 and in_dom[z] and in_dom[z1]:
                    A_sc_unit[int(room_of_x[z]), int(room_of_x[z1])] += 1.0
            m_smart_shift = expander_metrics(A_smart_shift + A_smart_shift.T)
            m_sc_unit = expander_metrics(A_sc_unit + A_sc_unit.T)

            # 7. Anomalous E_anom +1*G in RAW affine x (contrasting raw x vs Smart phi(P)!)
            apts_by_k = entry["anom_pts_by_k"]
            A_anom_raw1 = np.zeros((R, R), dtype=np.float64)
            for k in range(1, p):
                k2 = (k + 1) % p
                if k2 == 0:
                    continue
                x1 = apts_by_k[k][0]
                x2 = apts_by_k[k2][0]
                if in_dom[x1] and in_dom[x2]:
                    A_anom_raw1[int(room_of_x[x1]), int(room_of_x[x2])] += 1.0
            assert np.array_equal(A_anom_raw1, A_anom_raw1.T)
            m_anom_raw1 = expander_metrics(A_anom_raw1)

            exp2[b]["slicings"][slicing] = {
                "glv_triples": {
                    "total": triples_total,
                    "distinct_3": triples_3,
                    "distinct_2": triples_2,
                    "distinct_1": triples_1,
                    "frac_3": triples_3 / triples_total if triples_total > 0 else 0.0,
                    "birthday_pred_3": pred_3,
                },
                "glv_x": m_glv_x,
                "glv_pts_d_avg": m_glv_pts["d_avg"],
                "glv_pts_ramanujan": m_glv_pts["ramanujan_d"],
                "glv_all_Fp": m_glv_all,
                "shifts": shift_metrics,
                "union_glv_plus1G": m_union,
                "haar_3cycle": m_haar,
                "smart_n_eq_p_phiG_shift": m_smart_shift,
                "single_clock_unit_shift": m_sc_unit,
                "anom_raw_x_plus1G": m_anom_raw1,
            }
    return exp2


def gauss_reduce_glv_lattice(p: int, beta: int):
    """Exact Gauss 2D lattice reduction of {(x, beta*x mod p)} basis {(p, 0), (beta, 1)}."""
    v1 = [p, 0]
    v2 = [beta, 1]
    while True:
        if v2[0] * v2[0] + v2[1] * v2[1] < v1[0] * v1[0] + v1[1] * v1[1]:
            v1, v2 = v2, v1
        num = v1[0] * v2[0] + v1[1] * v2[1]
        den = v1[0] * v1[0] + v1[1] * v1[1]
        mu = (2 * num + den) // (2 * den) if num >= 0 else -((-2 * num + den) // (2 * den))
        if mu == 0:
            break
        v2 = [v2[0] - mu * v1[0], v2[1] - mu * v1[1]]
    return v1, v2


def sinc_pi(z: float) -> float:
    return 1.0 if abs(z) < 1e-12 else math.sin(math.pi * z) / (math.pi * z)


def run_eisenstein_diagnostic(ladder, exp2_res):
    """
    Explains the O(1) Eisenstein-lattice spectral floor of x -> beta*x mod p at the k = b/2 waist,
    both on the b=8..16 ladder and at Bitcoin's real 256-bit secp256k1 Eisenstein lattice angle.
    """
    ladder_diag = []
    for e in ladder:
        b, p, beta = e["b"], e["p"], e["beta"]
        R = 1 << (b // 2)
        v1, v2 = gauss_reduce_glv_lattice(p, beta)
        cands = [v1, v2, [v1[0] - v2[0], v1[1] - v2[1]], [v1[0] + v2[0], v1[1] + v2[1]]]
        sinc_vals = [abs(sinc_pi(u / R) * sinc_pi(v / R)) for u, v in cands]
        # Exact second singular value of normalized A_all_Fp (LSB)
        A = np.zeros((R, R), dtype=np.float64)
        xs = np.arange(p, dtype=np.int64)
        np.add.at(A, (xs % R, ((beta * xs) % p) % R), 1.0)
        sv2 = float(np.linalg.svd(A / (p / R), compute_uv=False)[1])
        ladder_diag.append({
            "b": b,
            "R": R,
            "p": p,
            "v1": v1,
            "v2": v2,
            "max_sinc_pred": max(sinc_vals),
            "all_fp_sv2": sv2,
            "all_fp_mu2_lsb": exp2_res[b]["slicings"]["LSB"]["glv_all_Fp"]["mu2_norm"],
            "glv_mu2_lsb": exp2_res[b]["slicings"]["LSB"]["glv_x"]["mu2_norm"],
        })

    # Real 256-bit Bitcoin secp256k1 beta Eisenstein lattice vector
    p_secp = (1 << 256) - (1 << 32) - 977
    beta_secp = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    assert (beta_secp * beta_secp + beta_secp + 1) % p_secp == 0
    v1_s, v2_s = gauss_reduce_glv_lattice(p_secp, beta_secp)
    R_secp = 1 << 128
    a_ratio = abs(v1_s[0]) / float(R_secp)
    b_ratio = abs(v1_s[1]) / float(R_secp)
    secp_sinc_pred = abs(sinc_pi(a_ratio) * sinc_pi(b_ratio))

    # Match real secp256k1 Eisenstein angle across R in {64, 128, 256, 512}
    angle_sim = []
    for R in [64, 128, 256, 512]:
        a0 = round(a_ratio * R)
        b0 = round(b_ratio * R)
        best = None
        for da in range(-5, 6):
            for db in range(-5, 6):
                aa, bb = a0 + da, b0 + db
                cand = aa * aa + aa * bb + bb * bb
                if cand > 3 and is_prime(cand):
                    if best is None or abs(cand - R * R) < abs(best[0] - R * R):
                        best = (cand, aa, bb)
        p_sim, aa, bb = best
        beta_sim = (aa * pow(bb, -1, p_sim)) % p_sim
        assert (beta_sim * beta_sim + beta_sim + 1) % p_sim == 0
        xs = np.arange(p_sim, dtype=np.int64)
        bxs = (beta_sim * xs) % p_sim
        A_all = np.zeros((R, R), dtype=np.float64)
        np.add.at(A_all, (xs % R, bxs % R), 1.0)
        val_mask = np.array([pow((int(x) ** 3 + 7) % p_sim, (p_sim - 1) // 2, p_sim) == 1 for x in xs])
        A_val = np.zeros((R, R), dtype=np.float64)
        np.add.at(A_val, (xs[val_mask] % R, bxs[val_mask] % R), 1.0)
        m_all = expander_metrics(A_all + A_all.T)
        m_val = expander_metrics(A_val + A_val.T)
        sv2_all = float(np.linalg.svd(A_all / (p_sim / R), compute_uv=False)[1])
        angle_sim.append({
            "R": R,
            "p": p_sim,
            "a_over_R": aa / R,
            "b_over_R": bb / R,
            "all_fp_sv2": sv2_all,
            "all_fp_mu2": m_all["mu2_norm"],
            "valid_glv_mu2": m_val["mu2_norm"],
            "ramanujan_d": m_val["ramanujan_d"],
            "glv_over_ram": m_val["mu2_over_ram"],
        })

    return {
        "ladder_diag": ladder_diag,
        "secp256k1_v1_over_2pow128": [v1_s[0] / float(R_secp), v1_s[1] / float(R_secp)],
        "secp256k1_v2_over_2pow128": [v2_s[0] / float(R_secp), v2_s[1] / float(R_secp)],
        "secp256k1_sinc_sv2_pred": secp_sinc_pred,
        "secp256k1_angle_sim": angle_sim,
    }


# ---------------------------------------------------------------------------
# Pretty printing & CLI
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(description="Wave 24 Lane 2 Spectral & GLV Microscope")
    parser.add_argument("--json-out", type=str, default="", help="Optional path to dump JSON results (e.g. /tmp/microscope.json)")
    args = parser.parse_args()

    t0 = time.time()
    bits_list = [8, 10, 12, 14, 16]
    print("========================================================================================")
    print("  WAVE 24 LANE 2 — LINUX SPECTRAL & GLV MICROSCOPE (SKETCH 16)")
    print("========================================================================================")
    print("Discovering exact secp ladder + matched anomalous curves + verifying Smart Z/p^2Z lifts...")
    ladder = discover_ladder(bits_list)
    print(f"Ladder built & 100% verified in {time.time() - t0:.2f}s:\n")
    print(f"{'b':>3} {'N=2^b':>7} {'p':>7} {'p-2^b':>6} {'n(secp)':>8} {'beta':>7} {'lam':>7} {'E_anom(a,c)':>13} {'phi(G)':>7} {'SmartVer':>9}")
    for e in ladder:
        print(
            f"{e['b']:>3} {e['N']:>7} {e['p']:>7} {e['delta_p']:>6} {e['n']:>8} {e['beta']:>7} {e['lam']:>7} "
            f"{'(' + str(e['anom_a']) + ',' + str(e['anom_c']) + ')':>13} {e['smart_phi_G']:>7} {e['smart_verified_pts']:>9}"
        )

    # Run Experiment 1
    t1 = time.time()
    exp1_res, exp1_fits, sqrt2_err = run_experiment_1(ladder)
    print(f"\n[EXP 1 COMPLETE in {time.time() - t1:.2f}s | Exact y_even vs (x,y_par) sqrt(2) max rel err = {sqrt2_err:.2e}]")

    for split_name in ["square", "3b/4", "b-3"]:
        print(f"\n--- EXP 1: SPLIT = {split_name} ---")
        print(
            f"{'b':>2} {'(a,c)':>7} {'Family':<22} {'|V|':>6} {'||M||_op':>9} {'MP_rat':>7} {'||M||/sX':>8} "
            f"{'R_FKLMS':>8} {'W_bias':>7} {'max|G|':>8} {'G/sqrtp':>8} {'Gersh/sX':>8}"
        )
        for b in bits_list:
            s = exp1_res[b][split_name]
            ac = f"({s['a_bits']},{s['c_bits']})"
            for fam in [
                "secp_lsb_masked",
                "haar_masked",
                "anom_raw_x_masked",
                "anom_smart_yeven",
                "anom_smart_full",
                "single_clock_masked50",
                "single_clock_full",
                "secp_validX",
                "haar_total",
            ]:
                m = s["families"][fam]
                print(
                    f"{b:>2} {ac:>7} {fam:<22} {int(round(m['V_card'])):>6} {m['op_norm']:>9.3f} {m['mp_ratio']:>7.3f} "
                    f"{m['op_over_sqrtX']:>8.3f} {m['r_fklms']:>8.3f} {m['w_fklms_bias']:>7.3f} "
                    f"{m['max_offdiag']:>8.1f} {m['max_offdiag_over_sqrt_p']:>8.3f} {m['gersh_over_sqrtX']:>8.3f}"
                )
            print("-" * 105)

        print(f"\n  Power-Law Fits ({split_name}) across b in {{8,10,12,14,16}}:")
        print(f"  {'Family':<22} {'alpha_N':>8} {'alpha_S':>8} {'R2(op)':>8} {'gamma_N(SR)':>11} {'gamma_S(SR)':>11} {'R2(SR)':>8}")
        for fam, f in exp1_fits[split_name].items():
            print(
                f"  {fam:<22} {f['alpha_N']:>8.4f} {f['alpha_S']:>8.4f} {f['R2_op']:>8.5f} "
                f"{f['gamma_N_signRank']:>11.4f} {f['gamma_S_signRank']:>11.4f} {f['R2_signRank']:>8.5f}"
            )

    # Run Experiment 2
    t2 = time.time()
    exp2_res = run_experiment_2(ladder)
    print(f"\n[EXP 2 COMPLETE in {time.time() - t2:.2f}s]")

    for slicing in ["LSB", "MSB_trunc", "MSB_eq"]:
        print(f"\n--- EXP 2: GLV & SHIFT CROSS-ROOM COLLUSION EXPANDER ({slicing}, k = b/2) ---")
        print(
            f"{'b':>2} {'R':>4} {'3-Rm%':>8} {'Bday%':>8} {'d_eff':>6} {'Ram(d)':>7} "
            f"{'GLV_mu2':>8} {'GLV/Ram':>8} {'AllFp':>7} {'+1G_mu2':>8} {'+2G_mu2':>8} {'+3G_mu2':>8} "
            f"{'Union':>7} {'Haar3':>7} {'AnomRaw':>8} {'Smart_n=p':>9} {'SC+1':>7}"
        )
        for b in bits_list:
            e = exp2_res[b]
            sl = e["slicings"][slicing]
            gt = sl["glv_triples"]
            gx = sl["glv_x"]
            print(
                f"{b:>2} {e['R']:>4} {100*gt['frac_3']:>7.3f}% {100*gt['birthday_pred_3']:>7.3f}% "
                f"{gx['d_avg']:>6.1f} {gx['ramanujan_d']:>7.4f} "
                f"{gx['mu2_norm']:>8.4f} {gx['mu2_over_ram']:>8.3f} {sl['glv_all_Fp']['mu2_norm']:>7.4f} "
                f"{sl['shifts']['+1G']['mu2_norm']:>8.4f} {sl['shifts']['+2G']['mu2_norm']:>8.4f} "
                f"{sl['shifts']['+3G']['mu2_norm']:>8.4f} {sl['union_glv_plus1G']['mu2_norm']:>7.4f} "
                f"{sl['haar_3cycle']['mu2_norm']:>7.4f} {sl['anom_raw_x_plus1G']['mu2_norm']:>8.4f} "
                f"{sl['smart_n_eq_p_phiG_shift']['mu2_norm']:>9.4f} {sl['single_clock_unit_shift']['mu2_norm']:>7.4f}"
            )

    # Run Experiment 2B: Eisenstein-lattice spectral floor diagnostic (including real secp256k1 angle)
    t3 = time.time()
    eis_diag = run_eisenstein_diagnostic(ladder, exp2_res)
    print(f"\n[EXP 2B EISENSTEIN LATTICE DIAGNOSTIC in {time.time() - t3:.2f}s]")
    print(f"  {'b':>2} {'R':>4} {'p':>6} {'v1':>14} {'sinc_pred':>10} {'AllFp_sv2':>10} {'AllFp_mu2':>10} {'GLV_mu2':>9}")
    for row in eis_diag["ladder_diag"]:
        print(
            f"  {row['b']:>2} {row['R']:>4} {row['p']:>6} {str(row['v1']):>14} "
            f"{row['max_sinc_pred']:>10.4f} {row['all_fp_sv2']:>10.4f} {row['all_fp_mu2_lsb']:>10.4f} {row['glv_mu2_lsb']:>9.4f}"
        )
    v1r = eis_diag["secp256k1_v1_over_2pow128"]
    print(
        f"\n  REAL 256-bit secp256k1 (R=2^128): v1/R = ({v1r[0]:+.6f}, {v1r[1]:+.6f}), "
        f"sinc sv2 pred = {eis_diag['secp256k1_sinc_sv2_pred']:.6f}"
    )
    print(f"  {'R':>4} {'p':>7} {'a/R':>7} {'b/R':>7} {'AllFp_sv2':>10} {'AllFp_mu2':>10} {'GLV_mu2':>9} {'Ram(d)':>8} {'GLV/Ram':>8}")
    for row in eis_diag["secp256k1_angle_sim"]:
        print(
            f"  {row['R']:>4} {row['p']:>7} {row['a_over_R']:>7.4f} {row['b_over_R']:>7.4f} "
            f"{row['all_fp_sv2']:>10.4f} {row['all_fp_mu2']:>10.4f} {row['valid_glv_mu2']:>9.4f} "
            f"{row['ramanujan_d']:>8.4f} {row['glv_over_ram']:>8.3f}"
        )

    if args.json_out:
        # Strip large arrays from ladder before dumping JSON
        ladder_meta = [
            {k: v for k, v in e.items() if k not in (
                "pts_by_k", "k_by_pt", "valid_x_even_k", "valid_x_mask",
                "anom_pts_by_k", "anom_valid_x_even_k", "anom_valid_x_mask",
                "smart_phi_by_k", "smart_k_by_phi"
            )}
            for e in ladder
        ]
        payload = {
            "ladder": ladder_meta,
            "exp1_results": exp1_res,
            "exp1_fits": exp1_fits,
            "exp1_sqrt2_max_err": sqrt2_err,
            "exp2_results": exp2_res,
            "exp2_eisenstein": eis_diag,
        }
        with open(args.json_out, "w") as f:
            json.dump(payload, f, indent=2)
        print(f"\nSaved full JSON results to {args.json_out}")


if __name__ == "__main__":
    main()
