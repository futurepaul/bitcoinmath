#!/usr/bin/env python3
"""
Track 33 Verification Suite: 1-Term Rational Lyapunov Riesz-Weil Engine &
Unconditional Arbitrary-Depth Bitcoin secp256k1 / NIST P-521 Lower Bounds.

Provides independent computational checks complementing the Lean 4 proofs in:
  - rhofloor/RhoFloor/Frontier/Track33Core.lean
  - rhofloor/RhoFloor/Frontier/Track33.lean

Specifically checks:
  1. Small-prime ground-truth tests of the discrete trapezoidal reproducing
     kernel (zero-aliasing reconstruction and prime-modulus L^1 transfer), plus
     exact rational checks of K_half <= 500001/300000 and K_full <= 3000005/1000000.
  2. Exact rational polynomial checks of the 1-term Lyapunov certificate
     (w(t) = 1 + (2/7) sin(pi*t), transfer upper bound lam = 53/40), gap g >= 1
     certificate, reciprocal-sine bound 1/sin(x) <= 1/x + x/3, Lean power
     intermediates, and finite-instance shifted-subset Riesz checks (m = 8).
  3. Concrete small-curve checks of the paired-sine sin^2 minorant (BIP-340),
     Taproot cos^2 minorant, bit-j shifted-sine minorant, and cubic shift-product
     nonsquareness (H(X + c1) H(X + c2) not a square for all distinct c1 != c2
     over test primes p >= 5).
  4. Exact rational arithmetic checks matching Lean's actual constants for all
     14 single-output flagships (A1.4), arbitrary bit-partition signRank / UPP
     (A2.1), and truncated multi-output bias bounds (A2.2), plus a small-prime
     ground-truth test of BOTH the exact block factorization identity AND the
     exact 2D dyadic grid-split identity.

Run strictly with:
    taskset -c 0 python3 -W error -B rhofloor/sketches/frontier_tracks/track33_riesz_weil_bitcoin_mc/verify_track33.py
"""

from __future__ import annotations

import cmath
import math
import random
from fractions import Fraction
import numpy as np

# ---------------------------------------------------------------------------
# Exact literal Bitcoin secp256k1 & NIST P-521 parameters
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
assert (1 << 255) < SECP_P < (1 << 256)
assert (1 << 255) < SECP_N < (1 << 256)
assert (1 << 520) < P521_P < (1 << 521)
assert (1 << 520) < P521_N < (1 << 521)


def fejer_kernel(R: int, phi: np.ndarray) -> np.ndarray:
    s = np.sin(math.pi * phi)
    out = np.empty_like(phi, dtype=np.float64)
    small = np.abs(s) < 1e-12
    out[small] = float(R)
    out[~small] = (np.sin(math.pi * R * phi[~small]) / s[~small]) ** 2 / float(R)
    return out


def trapezoidal_kernel(A: int, B: int, c_shift: int, phi: np.ndarray) -> np.ndarray:
    real_part = (A * fejer_kernel(A, phi) - B * fejer_kernel(B, phi)) / float(A - B)
    return np.exp(2j * math.pi * c_shift * phi) * real_part


def verify_section1_trapezoidal_kernel() -> None:
    print("[Section 1 / A1.1] Discrete Trapezoidal Reproducing Kernel (Finite-Sum Ground Truth)...")
    rng = np.random.default_rng(20261214)
    cases = [
        (7, 251, 2, 4, "half-cube (2^7 < p < 2^8, M=4N)"),
        (8, 251, 1, 2, "full-cube (p < 2^8, M=2N)"),
        (8, 509, 2, 4, "half-cube (2^8 < p < 2^9, M=4N)"),
        (9, 509, 1, 2, "full-cube (p < 2^9, M=2N)"),
    ]
    for m, p, a_mult, m_mult, label in cases:
        N = 1 << m
        B = N // 2
        A = a_mult * N
        M = m_mult * N
        c_shift = N // 2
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
        theo_K = (A / (A - B)) * (1.0 + 2.0 * max(0.0, 1.0 - p / A)) + (B / (A - B))
        L1_p = float(np.mean(np.abs(exact_F)))
        L1_M = float(np.mean(np.abs(grid_F)))
        assert max_err < 1e-9
        assert L1_p <= theo_K * L1_M + 1e-12
        print(f"  p={p:3d}, m={m}: [{label:32s}] err={max_err:.2e}, L1_p/L1_M={L1_p/L1_M:.4f} <= {theo_K:.4f}")

    # Exact rational modulus constants certified in Track33.lean (K_half_le_of_gap & K_full_le_of_gap)
    for name, q, m_full in [
        ("secp256k1 p", SECP_P, 256),
        ("secp256k1 n", SECP_N, 256),
        ("NIST P-521 p", P521_P, 521),
        ("NIST P-521 n", P521_N, 521),
    ]:
        assert 800000 * ((1 << m_full) - q) <= (1 << m_full)
        k_half = Fraction(5, 3) + Fraction(8, 3) * Fraction((1 << m_full) - q, 1 << m_full)
        k_full = Fraction(3, 1) + Fraction(4, 1) * Fraction((1 << m_full) - q, 1 << m_full)
        assert k_half <= Fraction(500001, 300000), f"{name}: k_half={float(k_half)}"
        assert k_full <= Fraction(3000005, 1000000), f"{name}: k_full={float(k_full)}"
        print(f"  {name:14s}: K_half={float(k_half):.9f} <= 500001/300000, K_full={float(k_full):.9f} <= 3000005/1000000")


def verify_section2_lyapunov_certificate() -> None:
    print("\n[Section 2 / A1.2] 1-Term Rational Lyapunov Certificate w(t)=1+(2/7)sin(pi*t), lam=53/40...")
    c = Fraction(2, 7)
    lam = Fraction(53, 40)
    A = lam - c
    B = lam * c
    assert A == Fraction(291, 280) and B == Fraction(106, 280)
    assert (B * B) * 78400 == 11236
    assert (2 * A * B - 1) * 78400 == -16708
    assert (A * A - 1) * 78400 == 6281
    disc = (-16708) ** 2 - 4 * 11236 * 6281
    assert disc == -3136000 < 0
    print(f"  Transfer quadratic (11236 s^2 - 16708 s + 6281)/78400: disc = {disc} < 0 (positive on R!)")

    # Gap g >= 1 certificate with M_gap = 1683/1400
    assert 283 * 283 > 2 * 200 * 200
    M_gap = Fraction(1683, 1400)
    assert M_gap == 1 + c * Fraction(283, 200) / 2
    g2 = (lam * c) ** 2
    g1 = 2 * (lam ** 2) * c - M_gap ** 2
    g0 = lam ** 2 - M_gap ** 2
    assert g2 + g1 + g0 > 0 and (-2 * g2 - g1) > 0 and g2 > 0
    print("  Gap g>=1 polynomial in t=1-s>=0: strictly positive coefficients verified!")

    # Base prefactor q=4: 1 + (2/7) * (1 + 14143/10000) / 4 = 164143/140000
    assert 14143 * 14143 > 2 * 10000 * 10000
    base_q4 = 1 + c * (1 + Fraction(14143, 10000)) / 4
    assert base_q4 == Fraction(164143, 140000)
    print(f"  q=4 base prefactor = {base_q4} = {float(base_q4):.7f}")

    # Reciprocal-sine inequality inv_sin_le_inv_add_div_three: 1/sin(x) <= 1/x + x/3 on (0, pi/2]
    xs = np.linspace(1e-5, math.pi / 2.0, 20000)
    margins = (1.0 / xs + xs / 3.0) - (1.0 / np.sin(xs))
    assert float(np.min(margins)) >= -1e-12
    print(f"  inv_sin_le_inv_add_div_three on (0, pi/2]: min slack = {float(np.min(margins)):.3e} >= 0")

    # Finite-instance check across all 255 nonempty subsets of [8] with shifted grids
    m_chk = 8
    M_chk = 2 * (1 << m_chk)
    alpha = 0.3719
    theta = (alpha + np.arange(M_chk)) / M_chk
    c_fac = [2.0 * np.abs(np.cos(math.pi * (1 << j) * theta)) for j in range(m_chk)]
    s_fac = [2.0 * np.abs(np.sin(math.pi * (1 << j) * theta)) for j in range(m_chk)]
    rng = random.Random(2026)
    max_ratio = 0.0
    for mask_S in range(1, 1 << m_chk):
        S = [j for j in range(m_chk) if (mask_S >> j) & 1]
        for a in [[0] * len(S), [1] * len(S), [rng.randint(0, 1) for _ in range(len(S))]]:
            prod = np.ones(M_chk)
            for j, bit in zip(S, a):
                prod *= s_fac[j] if bit else c_fac[j]
            val = float(np.mean(prod))
            bound = float(Fraction(9, 7)) * (float(lam) ** len(S))
            assert val <= bound + 1e-12
            max_ratio = max(max_ratio, val / bound)
    print(f"  Shifted subset Riesz check (255 subsets x 3 masks): max(val/bound)={max_ratio:.4f} <= 1")

    # Exact rational power bounds matching Track33.lean verbatim
    assert (lam ** 16) <= Fraction(141018, 100000) * (2 ** 6)
    assert (lam ** 128) <= Fraction(39101, 40000) * (2 ** 52)
    assert (lam ** 255) <= Fraction(40, 53) * (Fraction(39101, 40000) ** 2) * (2 ** 104)
    assert (lam ** 520) <= (lam ** 8) * (Fraction(39101, 40000) ** 4) * (2 ** 208)
    assert (Fraction(141018, 100000) ** 5) <= Fraction(5577, 1000)
    assert (lam ** 242) <= ((Fraction(5577, 1000) ** 3) * (lam ** 2) / (1 << 8)) * (2 ** 98)
    assert (Fraction(141018, 100000) ** 6) <= Fraction(786407, 100000)
    assert (lam ** 11) <= Fraction(2209911, 100000)
    assert (lam ** 491) <= (
        (Fraction(39101, 40000) ** 3)
        * Fraction(786407, 100000)
        * Fraction(2209911, 100000)
        / (1 << 7)
    ) * (2 ** 199)
    assert (lam ** 22) <= Fraction(141018, 100000) * (lam ** 6) * (2 ** 6)
    assert (lam ** 81) <= Fraction(5577, 1000) * lam * (2 ** 30)
    print("  All 8 Lean rational power bounds (exp=16, 22, 81, 128, 242, 255, 491, 520) exact-checked!")


def _poly_mul_mod(A: list[int], B: list[int], p: int) -> list[int]:
    out = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            out[i + j] = (out[i + j] + a * b) % p
    return out


def _poly_is_square_deg6_monic(P: list[int], p: int) -> bool:
    """For monic degree-6 P(X) = X^6 + p5 X^5 + ... + p0 over F_p (p >= 5),
    there is a UNIQUE candidate monic cubic Q(X) = X^3 + q2 X^2 + q1 X + q0 matching
    degrees 5, 4, 3: 2 q2 = p5, 2 q1 + q2^2 = p4, 2 q0 + 2 q1 q2 = p3.
    P is a square in F_p[X] iff Q(X)^2 == P(X) identically!"""
    assert len(P) == 7 and P[6] % p == 1
    inv2 = pow(2, -1, p)
    q2 = (P[5] * inv2) % p
    q1 = ((P[4] - q2 * q2) * inv2) % p
    q0 = ((P[3] - 2 * q1 * q2) * inv2) % p
    Q = [q0, q1, q2, 1]
    return _poly_mul_mod(Q, Q, p) == [c % p for c in P]


def _shifted_cubic_coeffs(a: int, b: int, c: int, p: int) -> list[int]:
    """Coefficients of (X + c)^3 + a(X + c) + b in F_p[X]."""
    return [
        (c * c * c + a * c + b) % p,
        (3 * c * c + a) % p,
        (3 * c) % p,
        1,
    ]


def verify_section3_minorants_and_elliptic_identities() -> None:
    print("\n[Section 3 / A1.3] Paired-Sine BIP-340, Taproot cos^2, Bit-j Shifted-Sine, & Cubic Shift...")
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
    kG = [None] * n
    cur = None
    for k in range(1, n):
        cur = ec_add(cur, G)
        kG[k] = cur
    assert ec_add(cur, G) is None

    def s_mask(q: int, t: int) -> float:
        return (1.0 if t % 2 == 0 else -1.0) * math.sin(math.pi * t / q)

    even_k_of_x = {kG[k][0]: k for k in range(1, n) if kG[k][1] % 2 == 0}
    V_test = {x for x in range(128) if (x & 1) == 0}

    # 1. BIP-340 paired-sine identity (4-char agreement weight vs 9-char sin^2 minorant)
    lhs = rhs = sin2_val = 0.0
    for k in range(1, n):
        x, y = kG[k]
        if x not in V_test:
            continue
        bip_sgn = 1.0 if (even_k_of_x[x] % 2 == 0) else -1.0
        lhs += bip_sgn * s_mask(n, k) * s_mask(p, y)
        rhs += math.sin(math.pi * k / n) * math.sin(math.pi * y / p)
        sin2_val += (math.sin(math.pi * k / n) ** 2) * (math.sin(math.pi * y / p) ** 2)
    assert abs(lhs - rhs) < 1e-10 and sin2_val <= rhs + 1e-12

    # 2. Taproot symmetric cos^2 minorant
    for k in range(1, n):
        mid = (n < 4 * k < 3 * n)
        sgn = -1.0 if mid else 1.0
        cval = math.cos(2.0 * math.pi * k / n)
        assert sgn * cval >= cval * cval - 1e-12

    # 3. Bit-j shifted-sine minorant
    for j in range(1, 8):
        for x in range(256):
            bit = (x >> j) & 1
            sgn = -1.0 if bit else 1.0
            ang = 2.0 * math.pi * (x + 0.5) / (1 << (j + 1))
            sval = math.sin(ang)
            assert sgn * sval >= sval * sval - 1e-12
            assert abs(sval * sval - (0.5 - 0.5 * math.cos(2.0 * ang))) < 1e-12

    # 4. Smooth cubic shift-product nonsquareness (smooth_cubic_shift_prod_not_isSquare):
    #    Check ALL distinct shift pairs (c1 != c2) over concrete smooth short Weierstrass cubics!
    cubic_cases = [
        (43, 0, 7),
        (101, -3, 5),
        (163, 0, 7),
    ]
    total_pairs = 0
    for cp, ca, cb in cubic_cases:
        disc = (4 * ca * ca * ca + 27 * cb * cb) % cp
        assert disc != 0, f"Singular curve mod {cp}"
        for c1 in range(cp):
            H1 = _shifted_cubic_coeffs(ca, cb, c1, cp)
            for c2 in range(c1 + 1, cp):
                H2 = _shifted_cubic_coeffs(ca, cb, c2, cp)
                prod = _poly_mul_mod(H1, H2, cp)
                assert not _poly_is_square_deg6_monic(prod, cp), (
                    f"Unexpected square H(X+{c1})H(X+{c2}) mod {cp}"
                )
                total_pairs += 1
    print(
        f"  BIP-340 paired-sine ({lhs:.4f} >= {sin2_val:.4f}), Taproot cos^2, bit-j shifted-sine, "
        f"and {total_pairs} smooth cubic shift-pairs nonsquareness verified!"
    )


def verify_section4_flagship_bounds() -> None:
    print("\n[Section 4 / A1.4] Exact Rational Verification of All 14 Single-Output Flagships...")
    secpC = (
        Fraction(500001, 300000)
        * Fraction(164143, 140000)
        * Fraction(40, 53)
        * (Fraction(39101, 40000) ** 2)
    )
    p521C = (
        Fraction(14143, 10000)
        * Fraction(500001, 300000)
        * Fraction(164143, 140000)
        * (Fraction(53, 40) ** 8)
        * (Fraction(39101, 40000) ** 4)
    )
    # 1. Curve membership isValidX
    assert 3 * secpC < (1 << 3)
    assert (1 << 23) / (3 * secpC) > 1984197
    assert (Fraction(1 << 23) / (3 * secpC)) ** 100 > (1 << 2092)
    assert 3 * p521C < (1 << 7)
    assert (1 << 52) / (3 * p521C) > 62620208638354
    assert (Fraction(1 << 52) / (3 * p521C)) ** 100 > (1 << 4583)

    # 2. Taproot symmetric ECDLP (MC >= 19 on secp256k1, MC >= 44 on P-521)
    assert 12 * secpC + Fraction(1, 1000) < (1 << 5)
    assert 12 * p521C + Fraction(1, 1000) < (1 << 9)

    # 3. BIP-340 / even-y lift_x(x) -> lsb(k) (MC >= 18 on secp256k1, MC >= 43 on P-521)
    assert 30 * secpC + Fraction(1, 1000) < (1 << 6)
    assert 30 * p521C + Fraction(1, 1000) < (1 << 10)

    # 4. Scalar multiplication single output bits: LSB, MSB, and EVERY bit j
    assert 9 * secpC + Fraction(1, 1000) < (1 << 4)
    assert 9 * p521C + Fraction(1, 1000) < (1 << 8)
    assert Fraction(200, 99) * (Fraction(9, 2) * 181 * secpC + Fraction(1, 1000)) < (1 << 12)
    assert Fraction(200, 99) * (Fraction(9, 2) * 365 * p521C + Fraction(1, 1000)) < (1 << 17)

    print(
        f"  secp256k1 (secpC={float(secpC):.6f}): "
        "isValidX MC>=21 (MAJ>2^20.92), Taproot MC>=19, BIP-340 MC>=18, LSB MC>=20, MSB MC>=20, ALL-bit MC>=12!"
    )
    print(
        f"  NIST P-521 (p521C={float(p521C):.6f}): "
        "isValidX MC>=46 (MAJ>2^45.83), Taproot MC>=44, even-y lift MC>=43, LSB MC>=45, MSB MC>=45, ALL-bit MC>=36!"
    )


def verify_section5_tier_A2_signRank_and_multioutput() -> None:
    print("\n[Section 5 / A2.1 & A2.2] Arbitrary-Partition signRank/UPP & Multi-Output Sharing...")
    lam = Fraction(53, 40)
    K_half = Fraction(500001, 300000)
    K_full_lean = Fraction(3000005, 1000000)  # Matches Track33.lean K_full_le_of_gap verbatim!

    # A2.1: Arbitrary bit-partition signRank matching Track33.lean rational constants verbatim
    # secp256k1: c242 = (5577/1000)^3 * (53/40)^2 / 2^8
    c242 = (Fraction(5577, 1000) ** 3) * (lam ** 2) / (1 << 8)
    assert (lam ** 242) <= c242 * (1 << 98)
    R_secp_coeff = 8 + 6 * K_half * Fraction(9, 7) * c242
    assert (53 ** 2) * R_secp_coeff < (1 << 16)
    sr_secp_val = math.sqrt((1 << 16) / float(R_secp_coeff))
    assert abs(sr_secp_val - 53.04104) < 1e-4
    assert math.ceil(math.log2(54)) == 6
    print(
        f"  A2.1 secp256k1 (242, 13): R_coeff={float(R_secp_coeff):.5f}, "
        f"sqrt(2^16/R_coeff)={sr_secp_val:.5f} > 53 => signRank >= 54, UPP >= 6!"
    )

    # NIST P-521: c491 = (39101/40000)^3 * (786407/100000) * (2209911/100000) / 2^7
    c491 = (
        (Fraction(39101, 40000) ** 3)
        * Fraction(786407, 100000)
        * Fraction(2209911, 100000)
        / (1 << 7)
    )
    assert (lam ** 491) <= c491 * (1 << 199)
    R_p521_coeff = 8 + 6 * Fraction(14143, 10000) * K_half * Fraction(9, 7) * c491
    assert (11759 ** 2) * R_p521_coeff < (1 << 32)
    sr_p521_val = math.sqrt((1 << 32) / float(R_p521_coeff))
    assert abs(sr_p521_val - 11759.00366) < 1e-4
    assert math.ceil(math.log2(11760)) == 14
    print(
        f"  A2.1 NIST P-521 (491, 29): R_coeff={float(R_p521_coeff):.5f}, "
        f"sqrt(2^32/R_coeff)={sr_p521_val:.5f} > 11759 => signRank >= 11760, UPP >= 14!"
    )

    # Small-prime ground-truth verification of A2.2:
    # (a) exact block factorization identity, AND (b) exact 2D dyadic grid-split identity!
    p_sm, m_sm, d_sm = 251, 7, 3
    Q_sm = 32  # Q * 2^d = 256 >= p_sm = 251, tail = 5
    M_sm = 1 << (m_sm + 2)  # 512
    L_sm = 1 << (m_sm + 2 - d_sm)  # 64
    c_bits = [1, 0, 1]

    def g_nat_sm(x: int) -> float:
        return -1.0 if (sum(c_bits[i] * ((x >> i) & 1) for i in range(d_sm)) & 1) else 1.0

    def block_sum_sm(phi: float) -> complex:
        return sum(g_nat_sm(x) * cmath.exp(2j * math.pi * phi * x) for x in range(Q_sm * (1 << d_sm)))

    def walsh_sm(phi: float) -> complex:
        return sum(g_nat_sm(r) * cmath.exp(2j * math.pi * phi * r) for r in range(1 << d_sm))

    def dirichlet_sm(phi: float) -> complex:
        return sum(cmath.exp(2j * math.pi * phi * q) for q in range(Q_sm))

    # (a) Exact factorization at all prime-modulus frequencies -xi / p_sm
    for xi in range(p_sm):
        phi = -xi / p_sm
        assert abs(block_sum_sm(phi) - walsh_sm(phi) * dirichlet_sm((1 << d_sm) * phi)) < 1e-9

    # (b) Exact 2D grid-split identity: t = t0 + r * L_sm (0 <= t0 < L_sm, 0 <= r < 2^d)
    for t0 in range(L_sm):
        d0 = dirichlet_sm(t0 / L_sm)
        for r in range(1 << d_sm):
            t = t0 + r * L_sm
            # Exact periodicity of Dirichlet factor: D_Q(2^d * t / M) == D_Q(t0 / L)
            assert abs(dirichlet_sm((1 << d_sm) * (t / M_sm)) - d0) < 1e-9
            # Exact argument rewrite of Walsh factor: t / M == (t0 / L + r) / 2^d
            assert abs(walsh_sm(t / M_sm) - walsh_sm((t0 / L_sm + r) / (1 << d_sm))) < 1e-9
    lhs_grid = sum(abs(block_sum_sm(t / M_sm)) for t in range(M_sm)) / M_sm
    exact_2d_split = (
        sum(
            abs(dirichlet_sm(t0 / L_sm))
            * (sum(abs(walsh_sm((t0 / L_sm + r) / (1 << d_sm))) for r in range(1 << d_sm)) / (1 << d_sm))
            for t0 in range(L_sm)
        )
        / L_sm
    )
    assert abs(lhs_grid - exact_2d_split) < 1e-11
    rhs_grid = (
        float(Fraction(9, 7))
        * (float(lam) ** d_sm)
        * ((2.0 / math.pi) * math.log(L_sm) + 2.0)
    )
    assert exact_2d_split <= rhs_grid + 1e-9

    # Exact rational margins for A2.2 matching Track33.lean verbatim!
    # secp256k1: d = 22, Q = 2^234 - 2^10, Q * 2^22 = SECP_P + 977, tail = 977, L = 2^235
    Q_secp = (1 << 234) - (1 << 10)
    assert Q_secp * (1 << 22) == SECP_P + 977
    assert Q_secp <= (1 << 234)
    assert (2.0 / 3.14) * 235 * 0.6931471808 + 2.0 <= 106.0
    gL1_secp_exact = (
        K_full_lean * Fraction(9, 7) * (Fraction(141018, 100000) * (lam ** 6) * (1 << 6)) * 106
    )
    assert gL1_secp_exact <= 200000
    secpC = (
        Fraction(500001, 300000)
        * Fraction(164143, 140000)
        * Fraction(40, 53)
        * (Fraction(39101, 40000) ** 2)
    )
    # Lean uses gL1 = 200000: bias_secp = (3 * secpC * (200000 + 977) + 1) / 2^23
    assert 3 * secpC * (200000 + 977) + 1 <= (1 << 20)
    bias_secp_lean = float((3 * secpC * (200000 + 977) + 1) / (1 << 23))
    assert abs(bias_secp_lean - 0.101289) < 1e-5 and bias_secp_lean < 0.125
    print(
        f"  A2.2 secp256k1 (d=22, tail=977): gL1_exact={float(gL1_secp_exact):.1f} <= 200000, "
        f"Lean bias={bias_secp_lean:.6f} < 1/8 (m=3) => MC >= 25, C_B2^nl >= 25!"
    )

    # NIST P-521: d = 81, Q = 2^440, Q * 2^81 = P521_P + 1, tail = 1, L = 2^441
    Q_p521 = 1 << 440
    assert Q_p521 * (1 << 81) == P521_P + 1
    assert (2.0 / 3.14) * 441 * 0.6931471808 + 2.0 <= 197.0
    gL1_p521_lean = (
        K_full_lean * Fraction(9, 7) * (Fraction(5577, 1000) * lam * (1 << 30)) * 197
    )
    p521C = (
        Fraction(14143, 10000)
        * Fraction(500001, 300000)
        * Fraction(164143, 140000)
        * (Fraction(53, 40) ** 8)
        * (Fraction(39101, 40000) ** 4)
    )
    assert 3 * p521C * (gL1_p521_lean + 1) + 1 <= (1 << 49)
    bias_p521_lean = float((3 * p521C * (gL1_p521_lean + 1) + 1) / (1 << 52))
    assert abs(bias_p521_lean - 0.096280) < 1e-5 and bias_p521_lean < 0.125
    print(
        f"  A2.2 NIST P-521 (d=81, tail=1): gL1_lean={float(gL1_p521_lean):.3e}, "
        f"Lean bias={bias_p521_lean:.6f} < 1/8 (m=3) => MC >= 84, C_B2^nl >= 84!"
    )


def main() -> None:
    verify_section1_trapezoidal_kernel()
    verify_section2_lyapunov_certificate()
    verify_section3_minorants_and_elliptic_identities()
    verify_section4_flagship_bounds()
    verify_section5_tier_A2_signRank_and_multioutput()
    print("\nALL TRACK 33 VERIFICATIONS PASSED (0 ERRORS, 0 WARNINGS).")


if __name__ == "__main__":
    main()
