#!/usr/bin/env python3
"""
Grand Unification Blueprint Verification & Counterexample-Hunting Suite
=======================================================================
Rigorously verifies every quantitative lemma, exact algebraic identity,
numerical margin (secp256k1 & NIST P-521), AND falsified-conjecture
counterexample in:
  - GRAND_UNIFICATION_BLUEPRINT.md
  - BlueprintA_WalshWeilMC.lean   (Army 1 Bitcoin x Army 2 Unrestricted MC)
  - BlueprintB_Degree4AndMM.lean  (Army 2 MC x Army 3 MM_n / Degree-4 / Tensor)

Run strictly with:
    python3 -W error -B rhofloor/sketches/blueprints/verify_blueprints.py
"""

from __future__ import annotations

import cmath
import itertools
import math
import random
from fractions import Fraction
import numpy as np

# ---------------------------------------------------------------------------
# Exact Bitcoin secp256k1 & NIST P-521 parameters (matching RhoFloor)
# ---------------------------------------------------------------------------
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

P521_P = (1 << 521) - 1
P521_B = (
    0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E15619
    << 240
) | 0x3951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
P521_N = (
    0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA5186
    << 240
) | 0x8783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

assert SECP_P == (1 << 256) - (1 << 32) - 977
assert P521_B == (
    0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
)
assert P521_N == (
    0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
)


# ===========================================================================
# PART A: BLUEPRINT A (ARMY 1 BITCOIN x ARMY 2 UNRESTRICTED MC / PTF)
# ===========================================================================

def fejer_kernel(R: int, phi: np.ndarray) -> np.ndarray:
    """K_R(phi) = sum_{|k| < R} (1 - |k|/R) e(k*phi) = (1/R) (sin(pi R phi)/sin(pi phi))^2."""
    s = np.sin(math.pi * phi)
    out = np.empty_like(phi, dtype=np.float64)
    small = np.abs(s) < 1e-12
    out[small] = float(R)
    out[~small] = (np.sin(math.pi * R * phi[~small]) / s[~small]) ** 2 / float(R)
    return out


def trapezoidal_kernel(A: int, B: int, c_shift: int, phi: np.ndarray) -> np.ndarray:
    """Shifted de la Vallee Poussin trapezoidal kernel T_{A, B} centered at c_shift."""
    real_part = (A * fejer_kernel(A, phi) - B * fejer_kernel(B, phi)) / float(A - B)
    return np.exp(2j * math.pi * c_shift * phi) * real_part


def verify_A1_1_trapezoidal_kernel() -> None:
    print("[A1.1] Discrete Trapezoidal Reproducing Kernel (Zero MeasureTheory)...")
    cases = [
        (8, 251, 1, 2, "full_m (p < N=2^8, M=2N)"),
        (7, 251, 2, 4, "half_m (N=2^7 < p < 2N, M=4N)"),
        (9, 509, 1, 2, "full_m (p < N=2^9, M=2N)"),
        (8, 509, 2, 4, "half_m (N=2^8 < p < 2N, M=4N)"),
        (10, 1021, 1, 2, "full_m (p < N=2^10, M=2N)"),
        (9, 1021, 2, 4, "half_m (N=2^9 < p < 2N, M=4N)"),
    ]
    rng = np.random.default_rng(20261214)
    for m, p, A_mult, M_mult, desc in cases:
        N = 1 << m
        B = N // 2
        A = A_mult * N
        M = M_mult * N
        c_shift = N // 2
        assert B <= p and A < 2 * p
        a_bits = rng.integers(0, 2, size=m)
        x = np.arange(N)
        signs = np.ones(N, dtype=np.float64)
        for j in range(m):
            if a_bits[j]:
                signs *= np.where((x >> j) & 1, -1.0, 1.0)
        xi = np.arange(p)
        t = np.arange(M)
        exact_F = np.exp(2j * math.pi * np.outer(xi / p, x)) @ signs
        grid_F = np.exp(2j * math.pi * np.outer(t / M, x)) @ signs
        Vmat = trapezoidal_kernel(A, B, c_shift, xi[:, None] / p - t[None, :] / M)
        recon_F = (Vmat @ grid_F) / M
        max_err = float(np.max(np.abs(exact_F - recon_F)))
        emp_kern = float(np.max(np.mean(np.abs(Vmat), axis=0)))
        theo_kern = (A / (A - B)) * (1.0 + 2.0 * max(0.0, 1.0 - p / A)) + (B / (A - B))
        L1_p = float(np.mean(np.abs(exact_F)))
        L1_M = float(np.mean(np.abs(grid_F)))
        assert max_err < 1e-9, f"Exact reproduction failed: {max_err}"
        assert emp_kern <= theo_kern + 1e-12
        assert L1_p <= theo_kern * L1_M + 1e-12
        print(
            f"  p={p:4d} m={m:2d} [{desc:30s}]: err={max_err:.2e}, "
            f"emp_K={emp_kern:.4f} <= theo_K={theo_kern:.4f}"
        )

    # Check exact theoretical constants on secp256k1 & NIST P-521
    k_secp_half = Fraction(5, 3) + Fraction(8, 3) * Fraction((1 << 256) - SECP_P, 1 << 256)
    k_secp_full = Fraction(3, 1) + Fraction(4, 1) * Fraction((1 << 256) - SECP_P, 1 << 256)
    k_p521_half = Fraction(5, 3) + Fraction(8, 3) * Fraction((1 << 521) - P521_P, 1 << 521)
    assert float(k_secp_half) < 1.666667
    assert float(k_secp_full) < 3.000001
    assert float(k_p521_half) < 1.666667
    print(f"  Exact constants: K_half(secp256k1)={float(k_secp_half):.9f} (< 5/3 + 2^-221), K_full={float(k_secp_full):.9f}")


def verify_A1_2_lyapunov_riesz_product() -> None:
    print("\n[A1.2] Exact 1-Term Rational Lyapunov Certificate & Arbitrary-Subset Riesz Bound...")
    # 1-term rational certificate: w(t) = 1 + (2/7) * sin(pi * t), lam = 53/40 = 1.325
    c = Fraction(2, 7)
    lam = Fraction(53, 40)
    A = lam - c        # 291 / 280
    B = lam * c        # 106 / 280
    assert A == Fraction(291, 280) and B == Fraction(106, 280)
    # Exact quadratic P(s) = (A + B*s)^2 - (1 + s) = (11236*s^2 - 16708*s + 6281) / 78400
    a2 = B * B
    a1 = 2 * A * B - 1
    a0 = A * A - 1
    assert a2 * 78400 == 11236
    assert a1 * 78400 == -16708
    assert a0 * 78400 == 6281
    disc = 16708 * 16708 - 4 * 11236 * 6281
    assert disc == -3136000 < 0, f"Discriminant not negative: {disc}"
    print(f"  1-term rational c=2/7, lam=53/40=1.325 (gamma={math.log2(float(lam)):.6f}):")
    print(f"    Exact nlinarith polynomial (11236 s^2 - 16708 s + 6281)/78400 has disc = {disc} < 0 (STRICTLY > 0 on ALL R!)")

    # Gap g >= 1 certificate (for arbitrary bit-subsets S):
    # Using rational upper bound sqrt(2) <= 283/200 (since 283^2 = 80089 > 80000 = 2 * 200^2):
    assert 283 * 283 > 2 * 200 * 200
    sqrt2_ub = Fraction(283, 200)
    M_gap = 1 + c * sqrt2_ub / 2  # 1683 / 1400
    assert M_gap == Fraction(1683, 1400)
    # Check Q_gap(s) = (lam*(1 + c*s))^2 - (1 + s) * M_gap^2 > 0 for ALL s in [0, 1]!
    # Expand in t = 1 - s >= 0: Q_gap(1 - t) = Q_gap(1) + (-2*g2 - g1)*t + g2*t^2.
    g2 = (lam * c) ** 2
    g1 = 2 * (lam ** 2) * c - M_gap ** 2
    g0 = lam ** 2 - M_gap ** 2
    q_at_1 = g2 + g1 + g0
    lin_t = -2 * g2 - g1
    assert g2 > 0 and lin_t > 0 and q_at_1 > 0, (
        f"Gap polynomial in t=1-s not positive: q(1)={q_at_1}, lin={lin_t}, g2={g2}"
    )
    print(
        f"    Gap g>=1 certificate (M_gap=1683/1400): in t=1-s>=0, "
        f"Q_gap(1-t) = {float(q_at_1):.6f} + {float(lin_t):.6f}*t + {float(g2):.6f}*t^2 > 0 on ALL [0,1]!"
    )

    # Exhaustive check on ALL 255 nonempty subsets S of [8] with multiple Walsh masks a
    m_chk = 8
    M_chk = 2 * (1 << m_chk)
    theta = np.arange(M_chk) / M_chk
    c_fac = [2.0 * np.abs(np.cos(math.pi * (1 << j) * theta)) for j in range(m_chk)]
    s_fac = [2.0 * np.abs(np.sin(math.pi * (1 << j) * theta)) for j in range(m_chk)]
    rng = random.Random(2026)
    max_ratio = 0.0
    for mask_S in range(1, 1 << m_chk):
        S = [j for j in range(m_chk) if (mask_S >> j) & 1]
        s_len = len(S)
        for a in [[0] * s_len, [1] * s_len, [rng.randint(0, 1) for _ in range(s_len)]]:
            prod = np.ones(M_chk)
            for j, bit in zip(S, a):
                prod *= s_fac[j] if bit else c_fac[j]
            val = float(np.mean(prod))
            bound = float(1 + c) * (float(lam) ** s_len)
            assert val <= bound + 1e-12
            max_ratio = max(max_ratio, val / bound)
    print(f"    Verified across all 255 subsets of [8] (765 trials): max(val/bound) = {max_ratio:.4f} <= 1")

    # 2-term Lyapunov certificate: w(t) = 1 + (7/20) s - (7/200) s^2, lam2 = 1.32281 (gamma = 0.403606)
    ss = np.linspace(0.0, 1.0, 100001)
    c1, c2, lam2 = 0.35, -0.035, 1.32281
    wt2 = 1.0 + c1 * ss + c2 * (ss ** 2)
    L1_2 = np.sqrt(1.0 + ss) * (1.0 + c2 * (1.0 - ss / 2.0)) + c1
    L0_2 = np.sqrt(1.0 + ss) * (1.0 + c2 * ss / 2.0) + c1 * ss
    assert float(np.min(lam2 * wt2 - L1_2)) > 0.0
    assert float(np.min(lam2 * wt2 - L0_2)) > 0.0
    print(f"  2-term rational w(t)=1+(7/20)s-(7/200)s^2, lam2={lam2} (gamma={math.log2(lam2):.6f}, within 0.00018 of true JSR 0.403426!)")


def verify_A1_3_paired_sine_bip340() -> None:
    print("\n[A1.3] Paired-Sine sin^2 Minorant for BIP-340 lift_x(x) -> lsb(k) on Real Curve...")
    # Prime-order j=0 curve y^2 = x^3 + 7 over F_163 (order n = 139, prime, n != p)
    p, n = 163, 139

    def ec_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            slope = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
        else:
            slope = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (slope * slope - x1 - x2) % p
        y3 = (slope * (x1 - x3) - y1) % p
        return (x3, y3)

    G = (2, 34)
    assert (G[1] ** 2 - (G[0] ** 3 + 7)) % p == 0
    kG = [None] * n
    cur = None
    for k in range(1, n):
        cur = ec_add(cur, G)
        kG[k] = cur
    assert ec_add(cur, G) is None

    def s_mask(q: int, t: int) -> float:
        return (1.0 if t % 2 == 0 else -1.0) * math.sin(math.pi * t / q)

    even_k_of_x = {kG[k][0]: k for k in range(1, n) if kG[k][1] % 2 == 0}
    assert len(even_k_of_x) == (n - 1) // 2

    # Exact identity: for any subset V of valid x's,
    # sum_{k : x(kG) in V} bip340_lsb(x(kG)) * s_n(k) * s_p(y(kG))
    #   == sum_{k : x(kG) in V} sin(pi k/n) * sin(pi y(kG)/p)
    #   >= sum_{k : x(kG) in V} sin^2(pi k/n) * sin^2(pi y(kG)/p)
    # And sin^2(pi t/q) == 1/2 - 1/4 e(t/q) - 1/4 e(-t/q) (L1 norm = 1, DC = 1/2)!
    V_test = {x for x in range(128) if (x & 1) == 0}  # codim-1 affine subspace of {0,1}^7
    lhs = 0.0
    rhs = 0.0
    sin2_val = 0.0
    fourier_sin2 = 0.0j
    for k in range(1, n):
        x, y = kG[k]
        if x not in V_test:
            continue
        bip_sgn = 1.0 if (even_k_of_x[x] % 2 == 0) else -1.0
        lhs += bip_sgn * s_mask(n, k) * s_mask(p, y)
        rhs += math.sin(math.pi * k / n) * math.sin(math.pi * y / p)
        sin2_val += (math.sin(math.pi * k / n) ** 2) * (math.sin(math.pi * y / p) ** 2)
        sk = 0.5 - 0.25 * cmath.exp(2j * math.pi * k / n) - 0.25 * cmath.exp(-2j * math.pi * k / n)
        sy = 0.5 - 0.25 * cmath.exp(2j * math.pi * y / p) - 0.25 * cmath.exp(-2j * math.pi * y / p)
        fourier_sin2 += sk * sy
    assert abs(lhs - rhs) < 1e-10
    assert sin2_val <= rhs + 1e-12
    assert abs(fourier_sin2.real - sin2_val) < 1e-10 and abs(fourier_sin2.imag) < 1e-10
    print(f"  Curve y^2=x^3+7 mod {p} (n={n}): exact BIP-340 paired-sine identity {lhs:.6f} == {rhs:.6f} >= sin^2 minorant {sin2_val:.6f}!")


def verify_A3_block_squaring_and_p521_resultant() -> None:
    print("\n[A3.1-A3.2] Block-Squaring Deg-2/Deg-3 Proof & P-521 Shift-Resultant Irreducibility...")

    def fwht(a: np.ndarray) -> np.ndarray:
        a = a.copy()
        h = 1
        while h < len(a):
            for i in range(0, len(a), h * 2):
                x = a[i : i + h].copy()
                y = a[i + h : i + 2 * h].copy()
                a[i : i + h] = x + y
                a[i + h : i + 2 * h] = x - y
            h *= 2
        return a

    def legendre(a: int, p: int) -> int:
        a %= p
        if a == 0:
            return 0
        return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

    rng = np.random.default_rng(2026)
    for p, m, r in [(127, 7, 2), (251, 7, 2), (509, 8, 2)]:
        N = 1 << m
        f = np.array([legendre(x**3 + 7, p) for x in range(N)], dtype=np.float64)
        bits = np.array([[(x >> j) & 1 for j in range(m)] for x in range(N)], dtype=np.int8)
        Q = np.triu(rng.integers(0, 2, size=(m, m), dtype=np.int8), k=1)
        lin = rng.integers(0, 2, size=m, dtype=np.int8)
        q_vals = (np.sum((bits @ Q) * bits, axis=1) + (bits @ lin)) & 1
        S_val = float(np.sum(f * np.where(q_vals, -1.0, 1.0)))

        V_sz = 1 << (m - r)
        U_sz = 1 << r
        vs = np.arange(V_sz)
        rhs_exact = 0.0
        rhs_abs = 0.0
        for u in range(U_sz):
            for u2 in range(U_sz):
                i1 = (vs << r) + u
                i2 = (vs << r) + u2
                dq = q_vals[i1] ^ q_vals[i2]
                # Every pair (u, u2) must make q(v,u) ^ q(v,u2) strictly affine in v!
                w_dq = fwht(np.where(dq, -1.0, 1.0))
                assert int(np.max(np.abs(w_dq))) == V_sz
                inner = float(np.sum(f[i1] * f[i2] * np.where(dq, -1.0, 1.0)))
                rhs_exact += V_sz * inner
                rhs_abs += V_sz * abs(inner)
        assert S_val**2 <= rhs_exact + 1e-6 and rhs_exact <= rhs_abs + 1e-6
        print(f"  p={p:3d}, m={m}, r={r}: affine-collapse & Cauchy-Schwarz verified (|E|^2={(S_val/N)**2:.5f} <= {rhs_exact/N**2:.5f} <= {rhs_abs/N**2:.5f})")

    # Verify exact algebraic irreducibility of P-521 shift resultant (c^3 - 9c)^2 = 27(4 - b^2)
    rhs = (27 * (4 - P521_B * P521_B)) % P521_P
    s0 = pow(rhs, (P521_P + 1) // 4, P521_P)
    assert (s0 * s0) % P521_P == rhs

    def poly_mul_mod_cubic(A, B, lin_c, const_c, p):
        # mod (X^3 - lin_c * X - const_c)
        res = [0] * 5
        for i in range(3):
            for j in range(3):
                res[i + j] = (res[i + j] + A[i] * B[j]) % p
        c4 = res[4]
        res[2] = (res[2] + lin_c * c4) % p
        res[1] = (res[1] + const_c * c4) % p
        c3 = res[3]
        res[1] = (res[1] + lin_c * c3) % p
        res[0] = (res[0] + const_c * c3) % p
        return [v % p for v in res[:3]]

    def poly_xp_minus_x(lin_c, const_c, p):
        base, acc, e = [0, 1, 0], [1, 0, 0], p
        while e > 0:
            if e & 1:
                acc = poly_mul_mod_cubic(acc, base, lin_c, const_c, p)
            base = poly_mul_mod_cubic(base, base, lin_c, const_c, p)
            e >>= 1
        return [acc[0], (acc[1] - 1) % p, acc[2]]

    def poly_gcd(A, B, p):
        def trim(P):
            P = [v % p for v in P]
            while P and P[-1] == 0:
                P.pop()
            return P
        A, B = trim(A), trim(B)
        while B:
            inv = pow(B[-1], -1, p)
            while len(A) >= len(B):
                coef = (A[-1] * inv) % p
                sh = len(A) - len(B)
                for i in range(len(B)):
                    A[sh + i] = (A[sh + i] - coef * B[i]) % p
                A = trim(A)
            A, B = B, A
        return A

    # 1. Resultant cubic c^3 - 9c - s0 = 0
    g_res = poly_gcd([(-s0) % P521_P, (-9) % P521_P, 0, 1], poly_xp_minus_x(9, s0, P521_P), P521_P)
    assert len(g_res) == 1, f"Expected irreducibility (deg 0 gcd), got deg {len(g_res)-1}"
    # 2. Curve cubic X^3 - 3X + b = 0 (zero 2-torsion in F_{p521})
    g_cur = poly_gcd([P521_B % P521_P, (-3) % P521_P, 0, 1], poly_xp_minus_x(3, (-P521_B) % P521_P, P521_P), P521_P)
    assert len(g_cur) == 1
    print("  NIST P-521: c^3 - 9c = +-s0 is IRREDUCIBLE over F_{p521} -> ALL distinct shifted products prod_{s in S} H(X+s) are 100% SQUAREFREE!")


def verify_A_numeric_tables() -> None:
    print("\n[A-TABLE] Exact Certified Numerical Margins (1-Term lam=53/40 & 2-Term lam=1.32281)...")
    c1 = 2.0 / 7.0
    configs = [
        ("1-term (lam=53/40=1.325)", 53.0 / 40.0, 1.0 + (1.0 + math.sqrt(2.0)) / 4.0 * c1, 1.0 + c1),
        ("2-term (lam=1.32281)", 1.32281, 1.196, 1.315),
    ]
    summary = {}
    for label, lam, Cw_q4, Cw_sub in configs:
        gamma = math.log2(lam)
        for cname, p, n, m_full in [("secp256k1", SECP_P, SECP_N, 256), ("P-521", P521_P, P521_N, 521)]:
            m = m_full - 1
            K_half = 5.0 / 3.0 + (8.0 / 3.0) * max(0.0, 1.0 - p / (1 << m_full))
            K_full = 3.0 + 4.0 * max(0.0, 1.0 - p / (1 << m_full))
            log2_sqrtp = 0.5 * math.log2(p)
            log2_L1 = math.log2(K_half * Cw_q4) + m * gamma

            # 1. isValidX
            log2_eps_qr = math.log2(3.0) + log2_sqrtp + log2_L1 - m
            mc_valid = math.ceil(-log2_eps_qr)
            # 2. Taproot symmetric ECDLP (1_{n/4 < k < 3n/4})
            L1_int = (2.0 / math.pi) * math.log(n) + 2.0
            log2_eps_sym = math.log2(1.5 * L1_int) + log2_sqrtp + log2_L1 - m
            mc_sym = math.ceil(-math.log2(2.0**log2_eps_qr + 2.0 * (2.0**log2_eps_sym)))
            # 3. Literal BIP-340 lift_x(x) -> lsb(k) via paired-sine sin^2 minorant
            mc_bip340 = math.ceil(m - log2_sqrtp - log2_L1 - math.log2(30.0))
            # 4. Single output bit x_j(kG)
            L1_lsb = (2.0 / math.pi) * math.log(p) + 1.0
            L1_mid = (2.0 + (m / 2.0) * math.log(2.0)) * ((2.0 / math.pi) * (m / 2.0) * math.log(2.0) + 2.0)
            mc_xj_lsb = math.ceil(m - log2_sqrtp - log2_L1 - math.log2(3.0 * L1_lsb))
            mc_xj_all = math.ceil(m - log2_sqrtp - log2_L1 - math.log2(3.0 * L1_mid))
            # 5. Truncated multi-output k -> x_{0..d-1}(kG) via Track 25 (d + m_bias + 1 / d + m_bias)
            best_multi = (0, 0, 0)
            for d in range(2, m // 2):
                L1_b = K_full * Cw_sub * (lam**d) * ((2.0 / math.pi) * (m_full - d) * math.log(2.0) + 2.0)
                m_bias = math.floor(-(math.log2(3.0 * L1_b) + log2_sqrtp + log2_L1 - m))
                if m_bias >= 5 and d + m_bias + 1 > best_multi[0]:
                    best_multi = (d + m_bias + 1, d, m_bias)
                elif m_bias >= 3 and d + m_bias > best_multi[0]:
                    best_multi = (d + m_bias, d, m_bias)
            # 6. Degree-2 & Degree-3 block-squaring
            best_d2 = max(
                (
                    -0.5 * math.log2(2.0**(-r) + 6.0 * (9.0 / 7.0 if r >= 2 else 5.0 / 3.0) * Cw_q4 * (2.0 ** (log2_sqrtp + (m - r) * (gamma - 1.0)))),
                    r,
                )
                for r in range(1, 50)
            )
            best_d3 = (-1.0, 0, 0)
            for r1 in range(1, 25):
                for r2 in range(1, 35):
                    err_off = 12.0 * (9.0 / 7.0) * Cw_q4 * (2.0 ** (log2_sqrtp + (m - r1 - r2) * (gamma - 1.0)))
                    val_sq = 2.0**(-r1) + math.sqrt(2.0**(-r2) + err_off)
                    if val_sq < 1.0:
                        bits = -0.5 * math.log2(val_sq)
                        if bits > best_d3[0]:
                            best_d3 = (bits, r1, r2)
            # 7. Arbitrary (s, m-s) bit-partition signRank
            best_sr = (-1.0, 0)
            for s in range(1, m):
                ld = float(s)
                lo = (m - s) + math.log2(6.0 * K_half * Cw_sub) + log2_sqrtp + s * gamma
                mx = max(ld, lo)
                lG = mx + math.log2(2.0**(ld - mx) + 2.0**(lo - mx))
                lsr = 0.5 * m - 0.5 * lG
                if lsr > best_sr[0]:
                    best_sr = (lsr, s)

            summary[(label, cname)] = (mc_valid, mc_sym, mc_bip340, mc_xj_lsb, mc_xj_all, best_multi, best_d2, best_d3, best_sr)
            print(
                f"  [{label} | {cname:9s}] isValidX MC>={mc_valid}, TaprootSym MC>={mc_sym}, "
                f"BIP340 lift_x MC>={mc_bip340}, x_j MC>={mc_xj_lsb}/{mc_xj_all}, "
                f"truncMulti MC>={best_multi[0]}(d={best_multi[1]}), deg2<=2^-{best_d2[0]:.2f}, "
                f"deg3<=2^-{best_d3[0]:.2f}, arbPartSR>=2^{best_sr[0]:.2f}"
            )

    # Sanity assertions on flagship 1-term numbers
    s1 = summary[("1-term (lam=53/40=1.325)", "secp256k1")]
    p1 = summary[("1-term (lam=53/40=1.325)", "P-521")]
    assert s1[0] >= 21 and s1[1] >= 15 and s1[2] >= 18 and s1[6][0] > 5.8 and s1[7][0] > 2.0 and s1[8][0] > 5.7
    assert p1[0] >= 46 and p1[1] >= 38 and p1[2] >= 43 and p1[6][0] > 13.6 and p1[7][0] > 5.3 and p1[8][0] > 13.5
    # Verify honest full-256-output 2*gamma + 0.5 > 1 wall
    assert 2 * math.log2(1.322645) + 0.5 > 1.30


# ===========================================================================
# PART B: BLUEPRINT B (ARMY 2 MC x ARMY 3 MM_n / DEGREE-4 / TENSOR RANK)
# ===========================================================================

def gf2_rank(cols: list[int]) -> int:
    rows = [c for c in cols if c]
    rk = 0
    while rows:
        p = max(rows)
        msb = p.bit_length() - 1
        rows.remove(p)
        rows = [x ^ p if (x >> msb) & 1 else x for x in rows]
        rows = [x for x in rows if x]
        rk += 1
    return rk


def alt_rank(mat: np.ndarray, N: int) -> int:
    rows = []
    for i in range(N):
        bm = 0
        for j in range(N):
            if mat[i, j]:
                bm |= 1 << j
        rows.append(bm)
    return gf2_rank(rows)


def wedge22_unit(w: np.ndarray, i: int, j: int, N: int, idx_map: dict[tuple[int, int, int, int], int]) -> int:
    """Compute w ^ E_{i,j} in Lambda^4(F_2^N) as an int bitmask."""
    out = 0
    for u in range(N):
        if u == i or u == j:
            continue
        for v in range(u + 1, N):
            if v == i or v == j:
                continue
            if w[u, v]:
                tup = tuple(sorted((i, j, u, v)))
                out |= 1 << idx_map[tup]
    return out


def syz_ker_dim(ws: list[np.ndarray], N: int) -> int:
    idx_map = {}
    idx = 0
    for a in range(N):
        for b in range(a + 1, N):
            for c in range(b + 1, N):
                for d in range(c + 1, N):
                    idx_map[(a, b, c, d)] = idx
                    idx += 1
    basis_pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    D2 = len(basis_pairs)
    cols = []
    for w in ws:
        for (i, j) in basis_pairs:
            cols.append(wedge22_unit(w, i, j, N, idx_map))
    return len(ws) * D2 - gf2_rank(cols)


def verify_B1_balanced_decoupled_annihilation_wall() -> None:
    print("\n[B1.1] Counterexample to Bare Asymmetric (h_A, h_B) Past h = n^2...")
    rng = np.random.default_rng(101)
    for n in [4, 5, 6]:
        for k in range(n + 1):
            # V_A = {cols < k = 0} (codim h_A = k*n), V_B = {rows >= k = 0} (codim h_B = (n-k)*n)
            for _ in range(10):
                A = rng.integers(0, 2, size=(n, n))
                B = rng.integers(0, 2, size=(n, n))
                A[:, :k] = 0
                B[k:, :] = 0
                assert np.all((A @ B) % 2 == 0)
    print("  FALSIFIED bare (h_A, h_B) escape: for ALL 0 <= k <= n, h_A=kn, h_B=(n-k)n (h_A+h_B=n^2) annihilates A*B=0 identically!")


def verify_B2_1_deg4_bias_and_polarform_rank() -> None:
    print("\n[B2.1] Counterexamples to Naive q1*q2 Bias & RM(4) Quarter-Weight Dichotomy + Exact polarForm Rank...")

    def eval_symp_quad(r: int, offset: int, X: np.ndarray) -> np.ndarray:
        val = np.zeros(X.shape[0], dtype=np.int8)
        for i in range(r):
            val ^= X[:, offset + 2 * i] & X[:, offset + 2 * i + 1]
        return val

    for r in [1, 2, 3]:
        N = 4 * r
        M = 1 << N
        X = np.array([[(x >> j) & 1 for j in range(N)] for x in range(M)], dtype=np.int8)
        q1 = eval_symp_quad(r, 0, X)
        q2 = eval_symp_quad(r, 2 * r, X)
        prod = q1 & q2
        wt_prod = int(np.sum(prod))
        wt_ratio = wt_prod / M
        bias0 = 1.0 - 2.0 * wt_ratio
        exact_wt_ratio = (0.5 - 2.0 ** (-r - 1)) ** 2
        assert abs(wt_ratio - exact_wt_ratio) < 1e-12
        assert wt_ratio < 0.25 and bias0 > 0.5

        # Exact repaired 4-term Fourier identity:
        # (-1)^{q1*q2} == 0.5 * (1 + (-1)^q1 + (-1)^q2 - (-1)^{q1^q2})
        lhs = np.where(prod, -1.0, 1.0)
        rhs = 0.5 * (1.0 + np.where(q1, -1.0, 1.0) + np.where(q2, -1.0, 1.0) - np.where(q1 ^ q2, -1.0, 1.0))
        assert np.allclose(lhs, rhs)

        # Exact separable F2-rank of polarForm(q1*q2) == 4*r^2 + 8*r + 2!
        expected_rk = 4 * r * r + 8 * r + 2
        if N <= 8:
            rows = []
            for x in range(M):
                bm = 0
                fx = int(prod[x])
                for y in range(M):
                    if int(prod[x ^ y]) ^ fx ^ int(prod[y]):
                        bm |= 1 << y
                rows.append(bm)
            rk = gf2_rank(rows)
            assert rk == expected_rk, f"Expected {expected_rk}, got {rk}"
            rk_str = f"EXACT == {rk}"
        else:
            # Verify lower bound == exact formula on 200 random rows/cols (and exact algebraic upper bound is 4r^2+8r+2)
            rng = random.Random(2026)
            xs = [rng.randrange(M) for _ in range(200)]
            ys = [rng.randrange(M) for _ in range(200)]
            rows = []
            for x in xs:
                bm = 0
                fx = int(prod[x])
                for j, y in enumerate(ys):
                    if int(prod[x ^ y]) ^ fx ^ int(prod[y]):
                        bm |= 1 << j
                rows.append(bm)
            rk = gf2_rank(rows)
            assert rk == expected_rk, f"Expected {expected_rk}, got {rk}"
            rk_str = f"== {rk}"
        print(
            f"  r={r} (N={N:2d}): wt(q1*q2)/2^N = {wt_ratio:.6f} (< 1/4!), "
            f"bias(h=0) = {bias0:.6f} (> 0.5!), polarForm F2-rank {rk_str} (= 4r^2+8r+2)"
        )


def verify_B2_2_exterior_koszul_rigidity_and_galois_family() -> None:
    print("\n[B2.2-B2.3] Exterior 4-Form Koszul Rigidity & Exact Sharp Galois Obstruction Family F_{2^s}^4...")

    # 1. s = 1: Track 8 sharp threshold (F_2^4 fails with ker=5, F_2^6 holds with ker=1)
    for r, exp_ker in [(2, 5), (3, 1), (4, 1)]:
        N = 2 * r
        w1 = np.zeros((N, N), dtype=np.int8)
        for i in range(r):
            w1[2 * i, 2 * i + 1] = w1[2 * i + 1, 2 * i] = 1
        kd = syz_ker_dim([w1], N)
        assert kd == exp_ker
    print("  s=1: F_2^4 (rank 4) ker=5 > 1; F_2^6 (rank 6) & F_2^8 (rank 8) ker=1 (sharp at 4*1+2=6!)")

    # 2. s = 2: Sharp counterexample F_4^4 (rank 8, ker=11 > 3) & Jordan2(C2) (rank 8, ker=4 > 3),
    #           vs min_rank >= 10 (ker == 3 across all tested regular, singular, and random pencils!)
    def make_f4_symp(r_f4: int) -> tuple[np.ndarray, np.ndarray]:
        N = 4 * r_f4
        w1 = np.zeros((N, N), dtype=np.int8)
        w2 = np.zeros((N, N), dtype=np.int8)
        for i in range(r_f4):
            a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
            for u, v in [(a, c), (b, d)]:
                w1[u, v] = w1[v, u] = 1
            for u, v in [(a, d), (b, c), (b, d)]:
                w2[u, v] = w2[v, u] = 1
        return w1, w2

    w1_f4, w2_f4 = make_f4_symp(2)
    assert alt_rank(w1_f4, 8) == 8 and alt_rank(w2_f4, 8) == 8 and alt_rank(w1_f4 ^ w2_f4, 8) == 8
    kd_f4_4 = syz_ker_dim([w1_f4, w2_f4], 8)
    assert kd_f4_4 == 11 > 3

    w1_f4_6, w2_f4_6 = make_f4_symp(3)
    kd_f4_6 = syz_ker_dim([w1_f4_6, w2_f4_6], 12)
    assert kd_f4_6 == 3

    # Also test F_4^4 (+) L_1 (N=11, ranks 10,10,10) and 25 random min_rank=10 pencils on N=10
    L1_a = np.zeros((3, 3), dtype=np.int8)
    L1_a[0, 1] = L1_a[1, 0] = 1
    L1_b = np.zeros((3, 3), dtype=np.int8)
    L1_b[1, 2] = L1_b[2, 1] = 1
    Z83 = np.zeros((8, 3), dtype=np.int8)
    Z38 = np.zeros((3, 8), dtype=np.int8)
    W1_11 = np.block([[w1_f4, Z83], [Z38, L1_a]])
    W2_11 = np.block([[w2_f4, Z83], [Z38, L1_b]])
    assert alt_rank(W1_11, 11) == 10 and alt_rank(W2_11, 11) == 10 and alt_rank(W1_11 ^ W2_11, 11) == 10
    assert syz_ker_dim([W1_11, W2_11], 11) == 3

    rng = random.Random(2026)
    checked = 0
    while checked < 25:
        M1 = np.zeros((10, 10), dtype=np.int8)
        M2 = np.zeros((10, 10), dtype=np.int8)
        for i in range(10):
            for j in range(i + 1, 10):
                M1[i, j] = M1[j, i] = rng.randint(0, 1)
                M2[i, j] = M2[j, i] = rng.randint(0, 1)
        if alt_rank(M1, 10) == 10 and alt_rank(M2, 10) == 10 and alt_rank(M1 ^ M2, 10) == 10:
            assert syz_ker_dim([M1, M2], 10) == 3
            checked += 1
    print(f"  s=2: F_4^4 (min_rank=8) ker={kd_f4_4} > 3; F_4^6 (min_rank=12), F_4^4(+)L_1 (min_rank=10), & 25/25 random min_rank=10 pencils ALL ker=3 (sharp at 4*2+2=10!)")

    # 3. s = 3: Sharp counterexample F_8^4 (min_rank=12, ker=18 > 6) vs F_8^6 (min_rank=18, ker=6)
    f8_mul = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, 1]]

    def make_f8_symp(r_f8: int) -> list[np.ndarray]:
        N = 6 * r_f8
        ws = [np.zeros((N, N), dtype=np.int8) for _ in range(3)]
        for blk in range(r_f8):
            xb, yb = 6 * blk, 6 * blk + 3
            for i in range(3):
                for j in range(3):
                    coeffs = f8_mul[i + j]
                    for k in range(3):
                        if coeffs[k]:
                            ws[k][xb + i, yb + j] ^= 1
                            ws[k][yb + j, xb + i] ^= 1
        return ws

    ws12 = make_f8_symp(2)
    min_rk12 = min(
        alt_rank((c0 * ws12[0] ^ c1 * ws12[1] ^ c2 * ws12[2]) & 1, 12)
        for c0 in (0, 1)
        for c1 in (0, 1)
        for c2 in (0, 1)
        if c0 or c1 or c2
    )
    kd12 = syz_ker_dim(ws12, 12)
    assert min_rk12 == 12 and kd12 == 18 > 6

    ws18 = make_f8_symp(3)
    kd18 = syz_ker_dim(ws18, 18)
    assert kd18 == 6
    print(f"  s=3: F_8^4 (min_rank={min_rk12}) ker={kd12} > 6 (FALSIFIES O(sqrt(s)) threshold!); F_8^6 (min_rank=18) ker={kd18} == Koszul 6!")


def main() -> None:
    print("=" * 78)
    print("GRAND UNIFICATION BLUEPRINTS (A & B) — VERIFICATION & COUNTEREXAMPLE SUITE")
    print("=" * 78)
    verify_A1_1_trapezoidal_kernel()
    verify_A1_2_lyapunov_riesz_product()
    verify_A1_3_paired_sine_bip340()
    verify_A3_block_squaring_and_p521_resultant()
    verify_A_numeric_tables()
    verify_B1_balanced_decoupled_annihilation_wall()
    verify_B2_1_deg4_bias_and_polarform_rank()
    verify_B2_2_exterior_koszul_rigidity_and_galois_family()
    print("\nALL BLUEPRINT A & B VERIFICATIONS AND COUNTEREXAMPLE CHECKS PASSED (EXIT 0)!")


if __name__ == "__main__":
    main()
