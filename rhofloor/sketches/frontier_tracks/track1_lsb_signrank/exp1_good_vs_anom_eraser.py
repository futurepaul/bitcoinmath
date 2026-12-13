#!/usr/bin/env python3
"""
Track 1 (Bounty #2C) — Eraser Test 1:
Matched Good (n != p, j=0 secp-like) vs. Anomalous (n = p) Curves on the EXACT SAME PRIMES p.

Tests across 5 models on each prime p:
  1. Good_j0_RawX   : y^2 = x^3 + b (prime order n != p), raw x-coords on y_even slice
  2. Anom_RawX      : y^2 = x^3 + a'x + b' (exact order n = p), raw x-coords on y_even slice
  3. Anom_SmartZ    : SAME anomalous curve, Smart Z/p^2Z Hensel-lifted coordinate z = phi(P) in Z/pZ
  4. Good_CanonLiftZ: Good curve (n != p) pushed through canonical Z/p^2Z lift + n*P~ in E_1(Z/p^2Z)
  5. Haar_Mask      : Random +/-1 signs on the Good_j0 valid-x mask (baseline)

Measures:
  (A) Unweighted shifted pair correlations C_2(c) and sin(pi*k/n)-weighted W_2(c)
  (B) Spectral norm ||M_V||_op, MP ratio, Forster R_FKLMS, Schatten-4 ratio S_4/op
  (C) Field additive energy E_+(A_0), E_+(A_1), signed additive energy sum_{c!=0} C_2(c)^2 / |V|^2
  (D) Sulmone-style curve-group additive energy E_oplus(I_H) of short coordinate interval [0, floor(sqrt(p)))
"""

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import math
import time
import random
import numpy as np

# ---------------------------------------------------------------------------
# Basic Number Theory & Short Weierstrass Curve Arithmetic mod p and mod p^2
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def ec_add_mod(P, Q, a: int, mod: int):
    """Affine EC addition over Z/modZ (mod = p or p^2). Returns None if non-invertible (or O)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0:
            return None
        num = (3 * x1 * x1 + a) % mod
        den = (2 * y1) % mod
    else:
        num = (y2 - y1) % mod
        den = (x2 - x1) % mod
    if math.gcd(den, mod) != 1:
        return "NONINV"
    lam = (num * pow(den, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)

def ec_mul_mod(k: int, P, a: int, mod: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_mod(R, Q, a, mod)
            if R == "NONINV":
                return "NONINV"
        Q = ec_add_mod(Q, Q, a, mod)
        if Q == "NONINV":
            return "NONINV"
        k >>= 1
    return R

def ec_points_fp(p: int, a: int, b: int):
    """Return list of affine points (x, y) on y^2 = x^3 + ax + b mod p."""
    # Precompute quadratic residues -> sqrt (works cleanly for p = 3 mod 4)
    assert p % 4 == 3
    exp = (p + 1) // 4
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        else:
            y = pow(rhs, exp, p)
            if (y * y) % p == rhs:
                pts.append((x, y))
                pts.append((x, p - y))
    return pts

def ec_order_fp(p: int, a: int, b: int) -> int:
    # Fast legendre count
    exp = (p - 1) // 2
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt

def find_matched_curves(target_p: int):
    """
    Find a prime p >= target_p with p = 1 (mod 3), p = 3 (mod 4) (secp256k1-shaped!)
    having BOTH:
      - Good j=0 curve y^2 = x^3 + b0 of prime order n != p (with p-1 != n and n > 7)
      - Anomalous curve y^2 = x^3 + a1*x + b1 of exact order p (non-singular, liftable!)
    """
    p = target_p
    while True:
        if p % 12 == 7 and is_prime(p):
            # 1. Search good j=0 curve y^2 = x^3 + b0
            good = None
            for b0 in [7, 1, 2, 3, 5, 6, 11, 13, 17, 19]:
                if b0 % p == 0:
                    continue
                n = ec_order_fp(p, 0, b0)
                if n != p and is_prime(n):
                    good = (0, b0, n)
                    break
            if good is None:
                p += 1
                continue

            # 2. Search anomalous curve y^2 = x^3 + a1*x + b1 with #E(F_p) = p
            anom = None
            for a1 in range(1, min(p, 80)):
                for b1 in range(1, min(p, 80)):
                    disc = (4 * a1**3 + 27 * b1**2) % p
                    if disc == 0:
                        continue
                    if ec_order_fp(p, a1, b1) == p:
                        # Check non-canonical lift has nonzero p-adic log on generator
                        anom = (a1, b1, p)
                        break
                if anom is not None:
                    break
            if anom is not None:
                return p, good, anom
        p += 1

def hensel_lift_point(x: int, y: int, a_lift: int, b_lift: int, p: int):
    """Hensel-lift (x, y) in E(F_p) to (x, y_lift) in E(Z/p^2Z) keeping x canonical in [0, p-1]."""
    p2 = p * p
    rhs = (x * x * x + a_lift * x + b_lift) % p2
    # We want y_lift = y + t*p s.t. (y + t*p)^2 = rhs (mod p^2)
    # y^2 + 2*y*t*p = rhs (mod p^2)
    diff = (rhs - y * y) % p2
    assert diff % p == 0
    q = (diff // p) % p
    assert y % p != 0
    t = (q * pow((2 * y) % p, -1, p)) % p
    y_lift = (y + t * p) % p2
    assert (y_lift * y_lift - rhs) % p2 == 0
    return (x, y_lift)

def ec_add_proj_p2(P, Q, a: int, p2: int):
    """Projective (X : Y : Z) addition on y^2 Z = x^3 + a x Z^2 + b Z^3 over Z/p^2Z.
    Wait: we use standard complete-enough projective formulas valid whenever P != +-Q mod p
    or handle doubling explicitly! Actually, standard Jacobian coordinates work cleanly over Z/p^2Z
    as long as inputs aren't O mod p; for formal group elements (Z = p*z0) we convert carefully."""
    raise NotImplementedError

# Better: exact projective curve arithmetic over Z/p^2Z using explicit affine/formal-group charts!
# On E(Z/p^2Z), every point is EITHER:
#   - affine (x, y) with Z = 1 (reduction mod p is affine != O), OR
#   - in the kernel E_1(Z/p^2Z) = { (s*p : 1 : 0) in (t = -x/y, w = -1/y) coordinates: t = u*p, w = 0 mod p^2 }!
# Wait: in Z/p^2Z, t = -x/y = u*p has t^2 = 0 (mod p^2), so w = -1/y = t^3 + ... = 0 (mod p^2)!
# Let's use homogeneous projective (X : Y : Z) with standard Weierstrass addition formulas (Bosma-Lenstra / complete Renes-Costello-Batina? Even simpler: standard projective works in two charts!).
# Actually, let's check: for scalar multiplication m * P~ where P~ is affine and m = p or n:
# In projective coords (X : Y : Z) on Y^2 Z = X^3 + a X Z^2 + b Z^3 over Z/p^2Z:
# At ANY step, if P and Q reduce mod p to distinct non-opposite affine points, affine addition works with ZERO division by p!
# Only when P_red = -Q_red (which happens ONLY at the very last step m*P~ when m = ord(P_red)!) do we land in E_1!
# Wait: during double-and-add for m * P~, we only ever add two points whose sum mod p is O at the VERY LAST addition
# if we compute (m-1)*P~ + P~!
# Let's verify that! Since ord(P_red) = m is prime, for any 1 <= r < m, r*P~ is strictly affine (Z=1)!
# So we compute Q~ = (m - 1) * P~ strictly in affine Z/p^2Z (NEVER hits O mod p!), and then compute Q~ + P~ in the
# projective/shifted chart! Let's derive Q~ + P~ for Q~ = (x1, y1), P~ = (x2, y2) with x1 = x2 (mod p), y1 = -y2 (mod p):

def smart_kernel_mul(m: int, P_lift, a_lift: int, b_lift: int, p: int) -> int:
    """
    Compute the formal-group coordinate u in Z/pZ of m * P_lift in E_1(Z/p^2Z),
    where ord(P_lift mod p) = m (prime > 3), so (m-1)*P_lift + P_lift = (X:Y:Z) in E_1(Z/p^2Z)
    with t = -X/Y = u*p (mod p^2).
    """
    p2 = p * p
    Q = ec_mul_mod(m - 1, P_lift, a_lift, p2)
    assert Q != "NONINV" and Q is not None
    x1, y1 = Q
    x2, y2 = P_lift
    # Check Q = -P_lift (mod p)
    assert (x1 - x2) % p == 0 and (y1 + y2) % p == 0, "m is not the order of P mod p!"
    # Let x2 - x1 = dx * p, y2 + y1 = dy * p (mod p^2).
    # We want P3 = Q + P_lift = (X3 : Y3 : Z3) in E_1(Z/p^2Z).
    # Write the line through Q and P_lift in projective coords (with Z = 1 at Q, P_lift):
    # Actually: shift to formal group parameter t = -x/y? Wait: at Q and P_lift, y1 != 0 mod p!
    # The line through Q=(x1,y1) and P=(x2,y2) is (y2 - y1)(x - x1) = (x2 - x1)(y - y1).
    # Since y2 - y1 = 2*y2 != 0 (mod p), write x = x1 + mu * (y - y1) where mu = (x2 - x1) / (y2 - y1) (mod p^2)!
    # Notice mu is divisible by p! Let mu = m0 * p (mod p^2)!
    # Substitute x = x1 + mu * (y - y1) into y^2 = x^3 + a*x + b:
    # Since mu^2 = 0 (mod p^2), x^3 = x1^3 + 3*x1^2*mu*(y - y1) (mod p^2)!
    #Wait: let's work in homogeneous (X, Y, Z) with x = X/Z, y = Y/Z and divide by Y^3!
    # Better: substitute x = x1 + mu*(y - y1) into the projective equation:
    # Wait: the 3rd intersection point P3' = -(Q + P_lift) lies on the line x = x1 + mu*(y - y1),
    # and in (s = Z/Y, t = X/Y) coordinates around O = (0:1:0):
    # Line: X - x1 Z = mu (Y - y1 Z)  =>  t - x1 s = mu (1 - y1 s).
    # Since s = O(p) (P3' is in E_1!) and mu = O(p):
    #   t = x1 s + mu (mod p^2)!
    # Curve: s = t^3 + a t s^2 + b s^3 = 0 (mod p^2) because t, s are both O(p) so cubic terms are O(p^3) = 0 (mod p^2)!!
    # WAIT A SECOND! CHECK THAT!
    # In E_1(Z/p^2Z): BOTH t = X/Y and s = Z/Y are divisible by p!
    # From the curve equation s = t^3 + a*t*s^2 + b*s^3, modulo p^2 we get s = 0 (mod p^2)!!
    # Therefore from the line equation t - x1*s = mu*(1 - y1*s), modulo p^2 we get:
    #   t(P3') = mu (mod p^2)!!
    # And P3 = -P3' negates Y (hence negates t = X/Y), so:
    #   t(P3) = -X(P3)/Y(P3) = +mu (mod p^2)!! (Wait: check sign of t = -X/Y: for P3' = (t:1:0), -P3' = (t:-1:0) = (-t:1:0), so -X(P3)/Y(P3) = +t(P3') = mu!)
    # Let's verify this directly! If Q + P_lift = O_lift (same x2 = x1 mod p^2, y2 = -y1 mod p^2), then mu = 0!
    den = (y2 - y1) % p2
    assert math.gcd(den, p) == 1
    mu = ((x2 - x1) * pow(den, -1, p2)) % p2
    assert mu % p == 0
    return (mu // p) % p

def build_tables_for_prime(target_p: int):
    p, (a0, b0, n_good), (a1, b1, n_anom) = find_matched_curves(target_p)
    assert n_anom == p and n_good != p

    # --- 1. Good j=0 curve ---
    pts_good = ec_points_fp(p, a0, b0)
    assert len(pts_good) + 1 == n_good
    # Pick a generator G_good with y != 0
    G_good = next(P for P in pts_good if P[1] != 0)
    # Enumerate k * G_good for k = 1..n_good-1
    k_of_pt_good = {}
    pt_of_k_good = [None] * n_good
    cur = G_good
    for k in range(1, n_good):
        k_of_pt_good[cur] = k
        pt_of_k_good[k] = cur
        cur = ec_add_mod(cur, G_good, a0, p)
    assert cur is None

    # Canonical y_even slice on Good_j0
    good_raw_valid = np.zeros(p, dtype=bool)
    good_raw_k = np.zeros(p, dtype=np.int64)
    for (x, y), k in k_of_pt_good.items():
        if y % 2 == 0:
            good_raw_valid[x] = True
            good_raw_k[x] = k

    # --- 2. Anomalous curve (n = p) ---
    pts_anom = ec_points_fp(p, a1, b1)
    assert len(pts_anom) + 1 == p
    G_anom = next(P for P in pts_anom if P[1] != 0)
    k_of_pt_anom = {}
    pt_of_k_anom = [None] * p
    cur = G_anom
    for k in range(1, p):
        k_of_pt_anom[cur] = k
        pt_of_k_anom[k] = cur
        cur = ec_add_mod(cur, G_anom, a1, p)
    assert cur is None

    anom_raw_valid = np.zeros(p, dtype=bool)
    anom_raw_k = np.zeros(p, dtype=np.int64)
    for (x, y), k in k_of_pt_anom.items():
        if y % 2 == 0:
            anom_raw_valid[x] = True
            anom_raw_k[x] = k

    # --- 3. Smart Z/p^2Z Hensel lift on Anomalous curve (n = p) ---
    # Choose non-canonical curve lift a1_lift = a1, b1_lift = b1 + delta*p so phi(G_anom) != 0
    b1_lift = b1
    for delta in range(p):
        cand_b = (b1 + delta * p) % (p * p)
        G_lift = hensel_lift_point(G_anom[0], G_anom[1], a1, cand_b, p)
        phi_G = smart_kernel_mul(p, G_lift, a1, cand_b, p)
        if phi_G != 0:
            b1_lift = cand_b
            break
    assert phi_G != 0, "Failed to find non-canonical lift!"

    anom_smart_valid = np.zeros(p, dtype=bool)
    anom_smart_k = np.zeros(p, dtype=np.int64)
    # Verify 100% linearity phi(k*G) == k * phi(G) mod p across ALL points!
    linear_ok = 0
    for k in range(1, p):
        P = pt_of_k_anom[k]
        P_lift = hensel_lift_point(P[0], P[1], a1, b1_lift, p)
        z = smart_kernel_mul(p, P_lift, a1, b1_lift, p)
        if z == (k * phi_G) % p:
            linear_ok += 1
        anom_smart_valid[z] = True
        anom_smart_k[z] = k
    assert linear_ok == p - 1, f"Smart lift linearity failed: {linear_ok}/{p-1}"

    # --- 4. Canonical Z/p^2Z lift + n*P_lift on GOOD curve (n != p) ---
    # Same exact Hensel-lift recipe (canonical x in [0, p-1], lift y to Z/p^2Z, multiply by group order n_good)!
    # Notice: because gcd(n_good, p) = 1, the lift error n_good * R does NOT vanish!
    b0_lift = (b0 + p) % (p * p)
    good_lift_valid = np.zeros(p, dtype=bool)
    good_lift_k = np.zeros(p, dtype=np.int64)
    # Multiple points can map to the same z in Z/pZ on a good curve! Record the y_even-filtered map
    # and also check collision count & mean sign per z-bucket!
    good_lift_sum = np.zeros(p, dtype=np.float64)
    good_lift_cnt = np.zeros(p, dtype=np.int64)
    good_lift_z_of_k = np.zeros(n_good, dtype=np.int64)
    for k in range(1, n_good):
        P = pt_of_k_good[k]
        P_lift = hensel_lift_point(P[0], P[1], a0, b0_lift, p)
        z = smart_kernel_mul(n_good, P_lift, a0, b0_lift, p)
        good_lift_z_of_k[k] = z
        if P[1] % 2 == 0:
            s = -1.0 if (k % 2 == 1) else 1.0
            good_lift_sum[z] += s
            good_lift_cnt[z] += 1
            if not good_lift_valid[z]:
                good_lift_valid[z] = True
                good_lift_k[z] = k

    return {
        "p": p,
        "good_params": (a0, b0, n_good),
        "anom_params": (a1, b1, n_anom),
        "phi_G": phi_G,
        "good_raw": (good_raw_valid, good_raw_k, n_good),
        "anom_raw": (anom_raw_valid, anom_raw_k, p),
        "anom_smart": (anom_smart_valid, anom_smart_k, p),
        "good_lift_z_of_k": good_lift_z_of_k,
        "good_lift_first": (good_lift_valid, good_lift_k, n_good),
        "good_lift_cnt": good_lift_cnt,
        "good_lift_sum": good_lift_sum,
    }

# ---------------------------------------------------------------------------
# Metrics: Shifted Correlations, Spectral / Sign-Rank Proxies, Additive Energy
# ---------------------------------------------------------------------------

def analyze_sign_signal(valid: np.ndarray, k_arr: np.ndarray, n: int, p: int, b_bits: int):
    """
    valid: bool array of length p
    k_arr: int array of length p (scalar k in [1, n-1] for valid positions)
    """
    # Unweighted sign vector g in {-1, 0, +1}^p
    g = np.zeros(p, dtype=np.float64)
    g[valid] = np.where((k_arr[valid] % 2) == 1, -1.0, 1.0)

    # Stage-C sin(pi*k/n)-weighted vector w in [-1, 1]^p
    w = np.zeros(p, dtype=np.float64)
    w[valid] = g[valid] * np.sin(math.pi * k_arr[valid] / n)

    V_size = int(valid.sum())

    # 1. Exact circular shifted pair correlations via FFT!
    # C_2(c) = sum_x g[x] * g[(x + c) mod p]
    fg = np.fft.fft(g)
    c2 = np.fft.ifft(np.abs(fg) ** 2).real
    c2_off = c2[1:]
    max_c2_sqrtp = float(np.max(np.abs(c2_off)) / math.sqrt(p))
    rms_c2_sqrtp = float(np.sqrt(np.mean(c2_off ** 2)) / math.sqrt(p))

    # Weighted W_2(c)
    fw = np.fft.fft(w)
    w2 = np.fft.ifft(np.abs(fw) ** 2).real
    w2_off = w2[1:]
    max_w2_sqrtp = float(np.max(np.abs(w2_off)) / math.sqrt(p))
    rms_w2_sqrtp = float(np.sqrt(np.mean(w2_off ** 2)) / math.sqrt(p))

    # 2. Field Additive Energies of A_0 (lsb=0) and A_1 (lsb=1)
    ind0 = (g > 0.5).astype(np.float64)
    ind1 = (g < -0.5).astype(np.float64)
    M0, M1 = float(ind0.sum()), float(ind1.sum())
    E0 = float(np.sum(np.abs(np.fft.fft(ind0)) ** 4) / p)
    E1 = float(np.sum(np.abs(np.fft.fft(ind1)) ** 4) / p)
    # Random expectation for subset of size M in Z_p: M^4/p + 2*M^2 - 2*M^3/p (approx M^4/p + 2*M^2)
    rand0 = (M0 ** 4) / p + 2.0 * (M0 ** 2) * (1.0 - M0 / p) ** 2
    rand1 = (M1 ** 4) / p + 2.0 * (M1 ** 2) * (1.0 - M1 / p) ** 2
    E0_ratio = E0 / rand0 if rand0 > 0 else 0.0
    E1_ratio = E1 / rand1 if rand1 > 0 else 0.0

    # Signed additive energy off-diagonal: sum_{c!=0} C_2(c)^2 / |V|^2
    # Note: for random signs on density-rho set of size V, E[C_2(c)^2] = V^2/p, so sum_{c!=0} ~ V^2 => ratio ~ 1.0!
    signed_E_off_ratio = float(np.sum(c2_off ** 2) / (V_size ** 2))

    # 3. Spectral norm, MP ratio, Forster R_FKLMS, Schatten-4 ratio on square split (a, b) with 2^(a+b) <= p
    a_sq = b_bits // 2
    b_sq = b_bits - a_sq
    X_sq, Y_sq = 1 << a_sq, 1 << b_sq
    N_box = X_sq * Y_sq
    M_sq = g[:N_box].reshape(Y_sq, X_sq).T  # shape (X_sq, Y_sq), entry (u, v) = g[u + X_sq * v]
    sv_sq = np.linalg.svd(M_sq, compute_uv=False)
    op_sq = float(sv_sq[0])
    s4_sq = float(np.sum(sv_sq ** 4) ** 0.25)
    V_box = float(np.sum(np.abs(M_sq) > 0.5))
    rho = V_box / N_box
    mp_edge = math.sqrt(rho) * (math.sqrt(X_sq) + math.sqrt(Y_sq))
    mp_rat_sq = op_sq / mp_edge if mp_edge > 0 else 0.0
    R_fklms_sq = V_box / (op_sq * math.sqrt(N_box)) if op_sq > 0 else 0.0
    s4_over_op_sq = s4_sq / op_sq if op_sq > 0 else 0.0

    # Unbalanced split (b_bits - 3, 3)
    b_unb = 3
    a_unb = b_bits - b_unb
    X_u, Y_u = 1 << a_unb, 1 << b_unb
    M_u = g[:X_u * Y_u].reshape(Y_u, X_u).T
    G_u = M_u.T @ M_u
    np.fill_diagonal(G_u, 0.0)
    max_G_unb_sqrtp = float(np.max(np.abs(G_u)) / math.sqrt(p))
    op_u = float(np.linalg.svd(M_u, compute_uv=False)[0])
    op_u_ratio = op_u / math.sqrt(X_u)

    # 4. Sulmone-style Curve-Group Additive Energy E_oplus(I_H) of short coordinate interval [0, H)
    H = int(math.isqrt(p))
    # Collect the scalars k (mod n) whose coordinate lies in [0, H)
    ks_short = k_arr[:H][valid[:H]]
    H_pts = len(ks_short)
    ind_k = np.zeros(n, dtype=np.float64)
    for kv in ks_short:
        ind_k[kv % n] += 1.0
    E_grp = float(np.sum(np.abs(np.fft.fft(ind_k)) ** 4) / n)
    rand_grp = (H_pts ** 4) / n + 2.0 * (H_pts ** 2) if H_pts > 0 else 1.0
    ap_ceil = (2.0 / 3.0) * (H_pts ** 3) + (1.0 / 3.0) * H_pts if H_pts > 0 else 1.0
    E_grp_vs_rand = E_grp / rand_grp
    E_grp_vs_ap = E_grp / ap_ceil

    return {
        "V": V_size,
        "max_C2_sqrtp": max_c2_sqrtp,
        "rms_C2_sqrtp": rms_c2_sqrtp,
        "max_W2_sqrtp": max_w2_sqrtp,
        "rms_W2_sqrtp": rms_w2_sqrtp,
        "E0_rat": E0_ratio,
        "E1_rat": E1_ratio,
        "signed_E_off": signed_E_off_ratio,
        "op_sq": op_sq,
        "mp_rat": mp_rat_sq,
        "R_fklms": R_fklms_sq,
        "s4_over_op": s4_over_op_sq,
        "op_u_sqrtX": op_u_ratio,
        "max_G_unb_sqrtp": max_G_unb_sqrtp,
        "H_pts": H_pts,
        "E_grp_vs_rand": E_grp_vs_rand,
        "E_grp_vs_ap": E_grp_vs_ap,
    }

def main():
    t0 = time.time()
    rng = random.Random(20261213)
    targets = [(8, 257), (9, 521), (10, 1031), (11, 2063)]

    print("=" * 116)
    print("TRACK 1 (BOUNTY #2C) — ERASER TEST 1: GOOD (n != p) vs. ANOMALOUS (n = p) ON EXACT SAME PRIMES p")
    print("=" * 116)

    for b_bits, targ in targets:
        data = build_tables_for_prime(targ)
        p = data["p"]
        a0, b0, n_good = data["good_params"]
        a1, b1, n_anom = data["anom_params"]
        print(f"\n[b={b_bits}, p={p} (mod 12={p%12})]  "
              f"Good j=0: y^2=x^3+{b0} (n={n_good}, t={p+1-n_good})  |  "
              f"Anom: y^2=x^3+{a1}x+{b1} (n=p={p}, Smart phi(G)={data['phi_G']}, 100% linear!)")

        # Build Haar_Mask baseline on same mask as Good_j0_RawX
        g_val, g_k, g_n = data["good_raw"]
        haar_k = np.zeros(p, dtype=np.int64)
        for x in range(p):
            if g_val[x]:
                haar_k[x] = rng.randrange(1, g_n)

        # Also inspect Good_CanonLiftZ collision stats
        cnt = data["good_lift_cnt"]
        nz_buckets = int(np.sum(cnt > 0))
        max_col = int(np.max(cnt))
        # Check correlation of z_lift with lsb(k) via normalized sum-of-signs per z bucket
        # (even if we give the adversary a voting oracle per z bucket!)
        nz_mask = cnt > 0
        lift_agree = float(np.sum(np.abs(data["good_lift_sum"][nz_mask])) / np.sum(cnt[nz_mask]))

        models = [
            ("Good_j0_RawX   ", data["good_raw"]),
            ("Anom_RawX      ", data["anom_raw"]),
            ("Anom_SmartZ    ", data["anom_smart"]),
            ("Good_CanonLiftZ", data["good_lift_first"]),
            ("Haar_Mask      ", (g_val, haar_k, g_n)),
        ]

        header = (f"{'Model':<16} | {'max|C2|/√p':>10} {'rmsC2/√p':>8} {'max|W2|/√p':>10} | "
                  f"{'R_FKLMS':>7} {'MP_rat':>6} {'S4/op':>5} {'opU/√X':>6} {'maxGu/√p':>8} | "
                  f"{'E0_rat':>6} {'sgnE_off':>8} | {'E⊕/rnd':>6} {'E⊕/AP':>6}")
        print(header)
        print("-" * len(header))
        for name, (val, k_arr, n_ord) in models:
            m = analyze_sign_signal(val, k_arr, n_ord, p, b_bits)
            print(f"{name:<16} | {m['max_C2_sqrtp']:10.3f} {m['rms_C2_sqrtp']:8.3f} {m['max_W2_sqrtp']:10.3f} | "
                  f"{m['R_fklms']:7.3f} {m['mp_rat']:6.3f} {m['s4_over_op']:5.2f} {m['op_u_sqrtX']:6.3f} {m['max_G_unb_sqrtp']:8.3f} | "
                  f"{m['E0_rat']:6.3f} {m['signed_E_off']:8.2f} | {m['E_grp_vs_rand']:6.2f} {m['E_grp_vs_ap']:6.3f}")
        print(f"  [Smart Z/p^2Z lift diagnostic on Good n!=p]: {nz_buckets}/{p} buckets hit (Poisson ~{(1-math.exp(-0.5))*p:.0f}), "
              f"max_coll={max_col}, per-bucket majority lsb-bias={lift_agree:.3f} (Anom_SmartZ=1.000, pure 1-pt=1.000)")

    print(f"\nDone in {time.time() - t0:.2f}s (single-threaded).")

if __name__ == "__main__":
    main()
