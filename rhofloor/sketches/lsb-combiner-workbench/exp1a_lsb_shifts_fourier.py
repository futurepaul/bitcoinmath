#!/usr/bin/env python3
"""
Wave 26C — Sketch 18, Experiment 1A:
Smuggler #2 (Bounty #2C): Algebraic Shift Identities (+G, x2, xlambda, -P),
F_p-Fourier Spectrum, L^4 Additive Energy, 2D Curve Fourier & Kohel-Shparlinski
+G Shift-Differencing Handle on lsb(k) across p in {349, 1051, 4159, 16477, 65647}.

Strictly compares genuine Bitcoin-shaped j=0 curves (y^2 = x^3 + 7, prime n != p)
against matched real anomalous curves (n = p on the EXACT SAME prime p!) in BOTH:
  - Smart p-adic lift coordinate phi(P) in Z/pZ (full & 50% y_even masked),
  - Raw affine x-coordinate on E_anom,
plus Haar-random masked controls (8 seeds).

Zero external dependencies beyond Python 3 + NumPy; BLAS threads strictly <= 16.
"""

import os

os.environ["OMP_NUM_THREADS"] = "16"
os.environ["OPENBLAS_NUM_THREADS"] = "16"
os.environ["MKL_NUM_THREADS"] = "16"

import json
import math
import time
import numpy as np


# ---------------------------------------------------------------------------
# Elliptic curve & Smart p-adic lift primitives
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


def enumerate_curve(p: int, a: int, c: int, n: int):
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
    valid_x_small_k = np.full(p, -1, dtype=np.int64)
    valid_x_mask = np.zeros(p, dtype=bool)
    xs_by_k = np.zeros(n, dtype=np.int64)
    ys_by_k = np.zeros(n, dtype=np.int64)

    cur = G
    for k in range(1, n):
        assert cur is not None
        pts_by_k[k] = cur
        k_by_pt[cur] = k
        x, y = cur
        xs_by_k[k] = x
        ys_by_k[k] = y
        valid_x_mask[x] = True
        if y % 2 == 0:
            valid_x_even_k[x] = k
        if y < (p + 1) // 2:
            valid_x_small_k[x] = k
        cur = ec_add(cur, G, a, p)
    assert cur is None
    assert int(valid_x_mask.sum()) == (n - 1) // 2
    return {
        "G": G,
        "pts_by_k": pts_by_k,
        "k_by_pt": k_by_pt,
        "xs_by_k": xs_by_k,
        "ys_by_k": ys_by_k,
        "valid_x_even_k": valid_x_even_k,
        "valid_x_small_k": valid_x_small_k,
        "valid_x_mask": valid_x_mask,
    }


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


def build_smart_lift(p: int, a: int, c: int, G, pts_by_k):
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
    check_ks = list(range(1, min(p, 128)))
    for k in check_ks:
        got = smart_phi_single(pts_by_k[k], a, b_lift, p, p2)
        assert got == (k * phi_G) % p
    phi_G_inv = pow(phi_G, -1, p)
    k_by_phi = np.zeros(p, dtype=np.int64)
    phi_by_k = np.zeros(p, dtype=np.int64)
    for k in range(1, p):
        z = (k * phi_G) % p
        phi_by_k[k] = z
        k_by_phi[z] = k
    return b_lift, phi_G, phi_by_k, k_by_phi


# ---------------------------------------------------------------------------
# Spectral & Fourier Analysis Helpers
# ---------------------------------------------------------------------------

def op_norm_and_fklms(M: np.ndarray, p: int):
    X, Y = M.shape
    G = M.T @ M
    evals = np.linalg.eigvalsh(G)
    op = float(math.sqrt(max(0.0, float(evals[-1]))))
    V_cnt = int(np.count_nonzero(M))
    rho = V_cnt / (X * Y)
    mp_edge = math.sqrt(rho) * (math.sqrt(X) + math.sqrt(Y))
    mp_rat = op / mp_edge if mp_edge > 0 else 0.0
    r_fklms = V_cnt / (op * math.sqrt(X * Y)) if op > 0 else 0.0
    G_off = G.copy()
    np.fill_diagonal(G_off, 0.0)
    max_off = float(np.max(np.abs(G_off))) if Y > 1 else 0.0
    return {
        "op_norm": op,
        "op_over_sqrtX": op / math.sqrt(X),
        "mp_rat": mp_rat,
        "r_fklms": r_fklms,
        "V_cnt": V_cnt,
        "max_G_over_sqrtp": max_off / math.sqrt(p),
    }


def make_grid(vec: np.ndarray, a: int, c: int) -> np.ndarray:
    """Reshape vec[0 : 2^(a+c)] into (2^a, 2^c) with x = u + 2^a * v (Fortran order)."""
    X, Y = 1 << a, 1 << c
    return vec[: X * Y].reshape((X, Y), order="F")


def fourier_and_energy_1d(g: np.ndarray, p: int):
    """
    Exact F_p Fourier transform g_hat(xi) = sum_{x=0}^{p-1} g[x] * exp(-2*pi*i*xi*x/p),
    exact L^4 additive energy E_4(g) = (1/p) * sum_xi |g_hat(xi)|^4,
    and set additive energy E(A_1) / (|A_1|^3/p), E(A_0) / (|A_0|^3/p) for g in {-1, 0, +1}.
    Note: g[x] = +1 if lsb=0, -1 if lsb=1, 0 if invalid.
    """
    ghat = np.fft.fft(g.astype(np.float64))
    mags = np.abs(ghat)
    max_nz = float(np.max(mags[1:]))
    arg_nz = int(np.argmax(mags[1:]) + 1)
    dc = float(mags[0])
    V_cnt = int(np.count_nonzero(g))
    # Parseval check: sum |g_hat|^2 == p * sum g^2 == p * V_cnt
    parseval_err = abs(float(np.sum(mags ** 2)) - p * V_cnt) / max(1.0, p * V_cnt)
    assert parseval_err < 1e-8, f"Parseval mismatch {parseval_err}"
    E4 = float(np.sum(mags ** 4)) / p
    # Normalized E4 / |V|^2: for random +-1 with density rho, E4 ~ |V|^2 + (p-1)*(|V|^2 / p) ~ 2*|V|^2
    E4_norm = E4 / (V_cnt ** 2) if V_cnt > 0 else 0.0

    # Set additive energy of A1 = {g == -1} (lsb=1) and A0 = {g == +1} (lsb=0)
    ind1 = (g < -0.5).astype(np.float64)
    ind0 = (g > 0.5).astype(np.float64)
    n1 = int(np.sum(ind1))
    n0 = int(np.sum(ind0))
    E_A1 = float(np.sum(np.abs(np.fft.fft(ind1)) ** 4)) / p
    E_A0 = float(np.sum(np.abs(np.fft.fft(ind0)) ** 4)) / p
    # Expected additive energy of random subset A of size m in F_p:
    # E_rand(A) = m^4 / p + (1 - m/p)^2 * (something)? More precisely:
    # E(A) = sum_d r(d)^2 where r(0) = m, sum_{d!=0} r(d) = m(m-1).
    # For random A of size m: E[E(A)] = m^2 + (m(m-1))^2/(p-1) + m(m-1)(p-m)/(p-1) ~ m^4/p + 2*m^2*(1 - m/p)
    # Wait: even cleaner, ratio to trivial lower bound m^4 / p AND excess (E(A) - m^4/p) / m^2!
    ex_A1 = (E_A1 - (n1 ** 4) / p) / (n1 ** 2) if n1 > 0 else 0.0
    ex_A0 = (E_A0 - (n0 ** 4) / p) / (n0 ** 2) if n0 > 0 else 0.0

    return {
        "V_cnt": V_cnt,
        "dc": dc,
        "max_nz": max_nz,
        "max_nz_over_sqrtp": max_nz / math.sqrt(p),
        "max_nz_over_p": max_nz / p,
        "argmax_xi": arg_nz,
        "E4": E4,
        "E4_over_V2": E4_norm,
        "E4_over_p2": E4 / (p * p),
        "n1": n1,
        "n0": n0,
        "E_A1_excess_over_n1sq": ex_A1,
        "E_A0_excess_over_n0sq": ex_A0,
    }


def curve_2d_fourier_and_shift_diff(xs_by_k: np.ndarray, ys_by_k: np.ndarray, p: int, n: int,
                                    smart_phi_by_k=None):
    r"""
    1. Verify full-curve x-only sum sum_{k=1}^{n-1} (-1)^k e_p(xi * x(kG)) == 0 for ALL xi.
    2. Compute exact y-only Fourier max_{eta != 0} |sum (-1)^k e_p(eta * y(kG))| / sqrt(p)
       and 2D curve Fourier max_{(xi, eta) != (0,0)} |sum (-1)^k e_p(xi x + eta y)| / sqrt(p)
       (exact all (xi, eta) for p <= 1100; eta in {0, 1, 2, 3, 7, 13} full xi-FFT for larger p).
    3. Directly verify the Kohel-Shparlinski +G shift-differencing Bombieri-Weil correlation:
       C_psi(d) = sum_{Q in E\{O}} e_p(xi*(x(Q) - x(Q+dG)) + eta*(y(Q) - y(Q+dG)))
       for d = 1..L (L = ceil(sqrt(p))), comparing secp vs Smart phi(P) (where |C_psi(d)| = p!).
    """
    ks = np.arange(1, n, dtype=np.int64)
    signs = np.where((ks & 1) == 1, -1.0, 1.0)  # (-1)^k: +1 if even, -1 if odd
    xs = xs_by_k[1:n]
    ys = ys_by_k[1:n]

    # 1. Exact x-only full-curve cancellation check
    hist_x = np.zeros(p, dtype=np.float64)
    np.add.at(hist_x, xs, signs)
    max_x_only_full = float(np.max(np.abs(np.fft.fft(hist_x))))
    assert max_x_only_full < 1e-9, f"Expected exact -P cancellation, got {max_x_only_full}"

    # 2. y-only exact full FFT
    hist_y = np.zeros(p, dtype=np.float64)
    np.add.at(hist_y, ys, signs)
    fy = np.abs(np.fft.fft(hist_y))
    max_y_only_over_sqrtp = float(np.max(fy[1:])) / math.sqrt(p)

    # Also for MSB(k) = (-1)^[k > n/2] (i.e. lsb(2k mod n))!
    msb_signs = np.where(ks <= (n - 1) // 2, 1.0, -1.0)
    hist_y_msb = np.zeros(p, dtype=np.float64)
    np.add.at(hist_y_msb, ys, msb_signs)
    fy_msb = np.abs(np.fft.fft(hist_y_msb))
    max_y_only_msb_over_sqrtp = float(np.max(fy_msb[1:])) / math.sqrt(p)

    # 3. 2D curve Fourier: sum_{k=1}^{n-1} (-1)^k e_p(xi*x_k + eta*y_k)
    # Note: for fixed eta, write z_k = (eta * y_k) mod p, and weight bin x_k by (-1)^k * exp(-2pi i eta y_k / p), then 1D FFT in xi!
    if p <= 1100:
        etas = list(range(1, (p + 1) // 2))  # conjugate symmetry covers eta and p-eta
        full_2d = True
    else:
        etas = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
        full_2d = False

    max_2d_lsb = 0.0
    max_2d_msb = 0.0
    two_pi_over_p = -2.0 * math.pi / p
    for eta in etas:
        phases = np.exp(1j * two_pi_over_p * ((eta * ys) % p))
        buf_lsb = np.zeros(p, dtype=np.complex128)
        np.add.at(buf_lsb, xs, signs * phases)
        m_lsb = float(np.max(np.abs(np.fft.fft(buf_lsb))))
        if m_lsb > max_2d_lsb:
            max_2d_lsb = m_lsb

        buf_msb = np.zeros(p, dtype=np.complex128)
        np.add.at(buf_msb, xs, msb_signs * phases)
        m_msb = float(np.max(np.abs(np.fft.fft(buf_msb))))
        if m_msb > max_2d_msb:
            max_2d_msb = m_msb

    # 4. Kohel-Shparlinski +G shift-differencing Bombieri-Weil verification:
    #    For (xi, eta) = (1, 1) and (0, 1) and (1, 0), compute C_psi(d) for d = 1..L
    L = int(math.isqrt(p))
    max_C_xy_over_sqrtp = 0.0
    max_C_x_over_sqrtp = 0.0
    max_C_y_over_sqrtp = 0.0
    # Vectorized over d = 1..L: sum_{k=1}^{n-1-d} exp(-2pi i ((xi*(x_k - x_{k+d}) + eta*(y_k - y_{k+d})) mod p)/p)
    # Wait: include wrap k+d mod n (skipping O where k+d == n)!
    for d in range(1, L + 1):
        # k in 1..n-1 with k + d != n
        # Indices in 0..n-2 correspond to k = 1..n-1
        k_idx = np.arange(0, n - 1)
        kp_idx = (k_idx + d) % n
        # Valid when k+1 + d != n, i.e., k_idx + 1 + d != n -> kp_idx != n-1?
        # Let's index directly on 1..n-1 using xs_by_k[1..n-1]:
        k1 = np.arange(1, n)
        k2 = (k1 + d) % n
        mask = k2 != 0
        dx = (xs_by_k[k1[mask]] - xs_by_k[k2[mask]]) % p
        dy = (ys_by_k[k1[mask]] - ys_by_k[k2[mask]]) % p
        val_xy = abs(complex(np.sum(np.exp(1j * two_pi_over_p * ((dx + dy) % p)))))
        val_x = abs(complex(np.sum(np.exp(1j * two_pi_over_p * dx))))
        val_y = abs(complex(np.sum(np.exp(1j * two_pi_over_p * dy))))
        if val_xy > max_C_xy_over_sqrtp:
            max_C_xy_over_sqrtp = val_xy
        if val_x > max_C_x_over_sqrtp:
            max_C_x_over_sqrtp = val_x
        if val_y > max_C_y_over_sqrtp:
            max_C_y_over_sqrtp = val_y
    max_C_xy_over_sqrtp /= math.sqrt(p)
    max_C_x_over_sqrtp /= math.sqrt(p)
    max_C_y_over_sqrtp /= math.sqrt(p)

    # Resulting exact Kohel-Shparlinski upper bound on |sum (-1)^k e_p(x + y)| using observed max_C_xy:
    # |S| <= sqrt(n-1) * sqrt((n-1)/L + max_C_xy) + L
    ks_bound_bw = math.sqrt(n) * math.sqrt(n / L + 8.0 * math.sqrt(p)) + L
    ks_bound_obs = math.sqrt(n) * math.sqrt(n / L + max_C_xy_over_sqrtp * math.sqrt(p)) + L

    smart_C_ratio = None
    if smart_phi_by_k is not None:
        # In Smart phi(P) coordinate, phi(Q) - phi(Q + dG) = -d*phi(G) mod p is CONSTANT!
        k1 = np.arange(1, p)
        k2 = (k1 + 1) % p
        mask = k2 != 0
        dphi = (smart_phi_by_k[k1[mask]] - smart_phi_by_k[k2[mask]]) % p
        val_smart = abs(complex(np.sum(np.exp(1j * two_pi_over_p * dphi))))
        smart_C_ratio = val_smart / p  # should be (p-2)/p -> 1.000!

    return {
        "max_x_only_full_err": max_x_only_full,
        "max_y_only_lsb_over_sqrtp": max_y_only_over_sqrtp,
        "max_y_only_msb_over_sqrtp": max_y_only_msb_over_sqrtp,
        "full_2d_scan": full_2d,
        "num_etas_scanned": len(etas),
        "max_2d_lsb_over_sqrtp": max_2d_lsb / math.sqrt(p),
        "max_2d_msb_over_sqrtp": max_2d_msb / math.sqrt(p),
        "L_shift": L,
        "max_C_xy_over_sqrtp": max_C_xy_over_sqrtp,
        "max_C_x_over_sqrtp": max_C_x_over_sqrtp,
        "max_C_y_over_sqrtp": max_C_y_over_sqrtp,
        "ks_bound_bw_over_p34": ks_bound_bw / (p ** 0.75),
        "ks_bound_obs_over_p34": ks_bound_obs / (p ** 0.75),
        "smart_C_d1_over_p": smart_C_ratio,
    }


def main():
    t0 = time.time()
    primes_bits = [(349, 8), (1051, 10), (4159, 12), (16477, 14), (65647, 16)]
    results = []

    print("=" * 96)
    print("WAVE 26C — SKETCH 18 EXPERIMENT 1A: lsb(k) ALGEBRAIC SHIFTS, F_p-FOURIER & L^4 ENERGY")
    print("=" * 96)

    for p, b in primes_bits:
        tp = time.time()
        n = curve_order_exact(p, 0, 7)
        assert p % 3 == 1 and is_prime(p) and is_prime(n) and n != p
        beta = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        assert (beta * beta + beta + 1) % p == 0

        secp = enumerate_curve(p, 0, 7, n)
        G = secp["G"]
        k_by_pt = secp["k_by_pt"]
        pts_by_k = secp["pts_by_k"]
        lam = k_by_pt[((beta * G[0]) % p, G[1])]
        assert (lam * lam + lam + 1) % n == 0

        # ------------------------------------------------------------------
        # 1. Exact Algebraic Shift Identities Verification (-P, +G, x2, xlam)
        # ------------------------------------------------------------------
        neg_ok = 0
        addG_flip = 0
        dbl_msb_ok = 0
        glv_law_ok = 0
        lam_odd = (lam % 2 == 1)
        for k in range(1, n):
            # -P
            if ((n - k) & 1) == (1 - (k & 1)):
                neg_ok += 1
            # +G (for k < n - 1)
            if k < n - 1 and (((k + 1) & 1) == (1 - (k & 1))):
                addG_flip += 1
            # x2: lsb(2k mod n) == 1[k > n/2]
            k2 = (2 * k) % n
            if (k2 & 1) == (1 if k > (n - 1) // 2 else 0):
                dbl_msb_ok += 1
            # xlambda exact parity law:
            # lk = lam*k - n * floor(lam*k / n) -> lsb(lk) = (lam*lsb(k) + floor(lam*k/n)) mod 2
            lk = (lam * k) % n
            q = (lam * k) // n
            expected_lsb_lk = ((k & 1) ^ (q & 1)) if lam_odd else (q & 1)
            if (lk & 1) == expected_lsb_lk:
                glv_law_ok += 1
        assert neg_ok == n - 1
        assert addG_flip == n - 2
        assert dbl_msb_ok == n - 1
        assert glv_law_ok == n - 1

        # Matched real anomalous curve on the EXACT SAME prime p
        a_anom, c_anom = find_anomalous_for_prime(p)
        anom = enumerate_curve(p, a_anom, c_anom, p)
        b_lift, phi_G, phi_by_k, k_by_phi = build_smart_lift(
            p, a_anom, c_anom, anom["G"], anom["pts_by_k"]
        )

        # Build 1D sign vectors g(x) in {-1, 0, +1} of length p
        # Convention: +1 if bit=0, -1 if bit=1, 0 if invalid
        ve = secp["valid_x_even_k"]
        vs = secp["valid_x_small_k"]
        mask_secp = ve >= 0

        g_secp_lsb = np.zeros(p, dtype=np.float64)
        g_secp_lsb[mask_secp] = np.where((ve[mask_secp] & 1) == 1, -1.0, 1.0)

        g_secp_lsb_small = np.zeros(p, dtype=np.float64)
        ms = vs >= 0
        g_secp_lsb_small[ms] = np.where((vs[ms] & 1) == 1, -1.0, 1.0)

        g_secp_msb = np.zeros(p, dtype=np.float64)
        g_secp_msb[mask_secp] = np.where(ve[mask_secp] > (n - 1) // 2, -1.0, 1.0)

        g_secp_glv = np.zeros(p, dtype=np.float64)
        g_secp_glv[mask_secp] = np.where((((lam * ve[mask_secp]) % n) & 1) == 1, -1.0, 1.0)

        # Differential products: D_{x2} = lsb(k) * MSB(k), D_{xlam} = lsb(k) * lsb(lam*k)
        g_secp_diff_x2 = g_secp_lsb * g_secp_msb
        g_secp_diff_glv = g_secp_lsb * g_secp_glv

        # Legendre / isValidSecpX baseline (+1 valid, -1 invalid, 0 at x^3+7=0)
        g_secp_validX = np.where(mask_secp, 1.0, -1.0)

        # Matched anomalous raw-x (y_even slice)
        ave = anom["valid_x_even_k"]
        mask_anom = ave >= 0
        g_anom_raw_lsb = np.zeros(p, dtype=np.float64)
        g_anom_raw_lsb[mask_anom] = np.where((ave[mask_anom] & 1) == 1, -1.0, 1.0)

        g_anom_raw_msb = np.zeros(p, dtype=np.float64)
        g_anom_raw_msb[mask_anom] = np.where(ave[mask_anom] > (p - 1) // 2, -1.0, 1.0)

        # Matched anomalous Smart phi(P) coordinate: FULL (z=1..p-1) & 50% y_even masked!
        g_smart_full_lsb = np.zeros(p, dtype=np.float64)
        g_smart_full_lsb[1:] = np.where((k_by_phi[1:] & 1) == 1, -1.0, 1.0)

        g_smart_full_msb = np.zeros(p, dtype=np.float64)
        g_smart_full_msb[1:] = np.where(k_by_phi[1:] > (p - 1) // 2, -1.0, 1.0)

        # y_even mask in phi-space: z in 1..p-1 where pts_by_k[k_by_phi[z]][1] is even
        smart_yeven_mask = np.zeros(p, dtype=bool)
        for z in range(1, p):
            k_z = int(k_by_phi[z])
            if anom["pts_by_k"][k_z][1] % 2 == 0:
                smart_yeven_mask[z] = True
        g_smart_yeven_lsb = np.zeros(p, dtype=np.float64)
        g_smart_yeven_lsb[smart_yeven_mask] = np.where(
            (k_by_phi[smart_yeven_mask] & 1) == 1, -1.0, 1.0
        )
        g_smart_yeven_msb = np.zeros(p, dtype=np.float64)
        g_smart_yeven_msb[smart_yeven_mask] = np.where(
            k_by_phi[smart_yeven_mask] > (p - 1) // 2, -1.0, 1.0
        )

        # Haar-random masked control (8 seeds) on exact same mask_secp
        rng = np.random.default_rng(180000 + p)
        haar_f = []
        haar_sq = []
        haar_unb = []
        a_sq, c_sq = b // 2, b // 2
        a_unb, c_unb = (3 * b) // 4, b - (3 * b) // 4
        for _ in range(8):
            gh = np.zeros(p, dtype=np.float64)
            gh[mask_secp] = rng.choice([-1.0, 1.0], size=int(mask_secp.sum()))
            haar_f.append(fourier_and_energy_1d(gh, p))
            haar_sq.append(op_norm_and_fklms(make_grid(gh, a_sq, c_sq), p))
            haar_unb.append(op_norm_and_fklms(make_grid(gh, a_unb, c_unb), p))

        def avg_dict(ds):
            return {k: float(np.mean([d[k] for d in ds])) for k in ds[0]}

        # Curve-progression submatrix K[u, v] = (-1)^lsb((u+v) mod n) for u, v in 1..S_k
        S_k = 1 << (b // 2)
        u_idx = np.arange(1, S_k + 1)[:, None]
        v_idx = np.arange(1, S_k + 1)[None, :]
        kv_sum = (u_idx + v_idx) % n
        K_prog = np.where(kv_sum == 0, 0.0, np.where((kv_sum & 1) == 1, -1.0, 1.0))
        K_prog_msb = np.where(kv_sum == 0, 0.0, np.where(kv_sum > (n - 1) // 2, -1.0, 1.0))
        prog_rank_lsb = int(np.linalg.matrix_rank(K_prog))
        prog_rank_msb = int(np.linalg.matrix_rank(K_prog_msb))
        prog_spec_lsb = op_norm_and_fklms(K_prog, p)
        prog_spec_msb = op_norm_and_fklms(K_prog_msb, p)

        # Wrapping strided curve-progression submatrix spanning ALL of [1..n-1] (stride s ~ n / S_k)
        stride = max(1, n // S_k)
        if stride % 2 == 0:
            stride += 1
        su_idx = ((np.arange(S_k) * stride + 1) % n)[:, None]
        sv_idx = ((np.arange(S_k) * stride + 1) % n)[None, :]
        kw_sum = (su_idx + sv_idx) % n
        K_wrap = np.where(kw_sum == 0, 0.0, np.where((kw_sum & 1) == 1, -1.0, 1.0))
        K_wrap_msb = np.where(kw_sum == 0, 0.0, np.where(kw_sum > (n - 1) // 2, -1.0, 1.0))
        wrap_spec_lsb = op_norm_and_fklms(K_wrap, p)
        wrap_spec_msb = op_norm_and_fklms(K_wrap_msb, p)

        # Evaluate 1D Fourier & L^4 energy + square/unbalanced M_V spectra across all families
        families = {
            "secp_lsb_yeven": g_secp_lsb,
            "secp_lsb_ysmall": g_secp_lsb_small,
            "secp_msb_yeven": g_secp_msb,
            "secp_glv_yeven": g_secp_glv,
            "secp_diff_x2": g_secp_diff_x2,
            "secp_diff_glv": g_secp_diff_glv,
            "secp_validX": g_secp_validX,
            "anom_raw_lsb": g_anom_raw_lsb,
            "anom_raw_msb": g_anom_raw_msb,
            "smart_yeven_lsb": g_smart_yeven_lsb,
            "smart_yeven_msb": g_smart_yeven_msb,
            "smart_full_lsb": g_smart_full_lsb,
            "smart_full_msb": g_smart_full_msb,
        }
        fam_stats = {}
        for name, vec in families.items():
            fam_stats[name] = {
                "fourier": fourier_and_energy_1d(vec, p),
                "sq": op_norm_and_fklms(make_grid(vec, a_sq, c_sq), p),
                "unb": op_norm_and_fklms(make_grid(vec, a_unb, c_unb), p),
            }
        fam_stats["haar_masked_8avg"] = {
            "fourier": avg_dict(haar_f),
            "sq": avg_dict(haar_sq),
            "unb": avg_dict(haar_unb),
        }

        # 2D Curve Fourier & Kohel-Shparlinski +G Shift-Differencing
        curve2d_secp = curve_2d_fourier_and_shift_diff(secp["xs_by_k"], secp["ys_by_k"], p, n)
        curve2d_anom = curve_2d_fourier_and_shift_diff(
            anom["xs_by_k"], anom["ys_by_k"], p, p, smart_phi_by_k=phi_by_k
        )

        rec = {
            "p": p,
            "b": b,
            "n": n,
            "beta": beta,
            "lam": lam,
            "anom_a": a_anom,
            "anom_c": c_anom,
            "smart_phi_G": phi_G,
            "shifts_verified": {
                "neg_P_exact": neg_ok == n - 1,
                "add_G_flips": addG_flip,
                "dbl_equals_msb_exact": dbl_msb_ok == n - 1,
                "glv_parity_law_exact": glv_law_ok == n - 1,
            },
            "curve_progression": {
                "size": S_k,
                "rank_lsb": prog_rank_lsb,
                "r_fklms_lsb": prog_spec_lsb["r_fklms"],
                "rank_msb": prog_rank_msb,
                "r_fklms_msb": prog_spec_msb["r_fklms"],
                "wrap_r_fklms_lsb": wrap_spec_lsb["r_fklms"],
                "wrap_r_fklms_msb": wrap_spec_msb["r_fklms"],
            },
            "families": fam_stats,
            "curve2d_secp": curve2d_secp,
            "curve2d_anom": curve2d_anom,
            "elapsed_s": time.time() - tp,
        }
        results.append(rec)

        print(f"\n[p={p}, b={b}, n={n}, anom=({a_anom},{c_anom}), t={rec['elapsed_s']:.2f}s]")
        print(f"  Curve progression {S_k}x{S_k}: unwrp rank={prog_rank_lsb}, R={prog_spec_lsb['r_fklms']:.3f} | "
              f"wrapping R_lsb={wrap_spec_lsb['r_fklms']:.3f}, R_msb={wrap_spec_msb['r_fklms']:.3f} (pi/2=1.571)")
        print(f"  {'Family':<18} {'max|g^|/√p':>10} {'max|g^|/p':>10} {'E4/|V|^2':>10} {'Sq R_FKLMS':>11} {'Unb |G|/√p':>11}")
        for name in [
            "secp_lsb_yeven", "secp_lsb_ysmall", "secp_msb_yeven", "secp_glv_yeven",
            "secp_diff_x2", "secp_diff_glv", "haar_masked_8avg", "secp_validX",
            "anom_raw_lsb", "smart_yeven_lsb", "smart_full_lsb", "smart_full_msb"
        ]:
            st = fam_stats[name]
            f = st["fourier"]
            print(f"  {name:<18} {f['max_nz_over_sqrtp']:10.3f} {f['max_nz_over_p']:10.4f} "
                  f"{f['E4_over_V2']:10.3f} {st['sq']['r_fklms']:11.3f} {st['unb']['max_G_over_sqrtp']:11.3f}")
        print(f"  2D Curve Fourier (secp): max_x_full={curve2d_secp['max_x_only_full_err']:.1e}, "
              f"y_only_lsb/√p={curve2d_secp['max_y_only_lsb_over_sqrtp']:.3f}, "
              f"2D_lsb/√p={curve2d_secp['max_2d_lsb_over_sqrtp']:.3f}, "
              f"2D_msb/√p={curve2d_secp['max_2d_msb_over_sqrtp']:.3f}")
        print(f"  +G Shift-Diff BW (L={curve2d_secp['L_shift']}): "
              f"secp max|C_xy|/√p={curve2d_secp['max_C_xy_over_sqrtp']:.3f} (BW<=8), "
              f"anom_raw max|C_xy|/√p={curve2d_anom['max_C_xy_over_sqrtp']:.3f}, "
              f"Smart |C(1)|/p={curve2d_anom['smart_C_d1_over_p']:.4f}")

    out_path = os.path.join(os.path.dirname(__file__), "exp1a_results.json")
    with open(out_path, "w") as fp:
        json.dump(results, fp, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
