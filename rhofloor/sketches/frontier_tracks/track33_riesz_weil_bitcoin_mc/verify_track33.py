#!/usr/bin/env python3
"""
Track 33 Verification Suite: 1-Term Rational Lyapunov Riesz-Weil Engine &
Unconditional Arbitrary-Depth Bitcoin secp256k1 / NIST P-521 Lower Bounds.

Independently verifies every exact algebraic identity, rational inequality,
small-prime ground-truth test, and concrete secp256k1 / NIST P-521 numerical
margin formalized in:
  - rhofloor/RhoFloor/Frontier/Track33Core.lean
  - rhofloor/RhoFloor/Frontier/Track33.lean

Run strictly with:
    python3 -W error -B rhofloor/sketches/frontier_tracks/track33_riesz_weil_bitcoin_mc/verify_track33.py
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
    print("[Section 1 / A1.1] Discrete Trapezoidal Reproducing Kernel (Zero MeasureTheory)...")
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

    # Exact rational modulus constants verified in Track33.lean
    for name, q, m_full in [
        ("secp256k1 p", SECP_P, 256),
        ("secp256k1 n", SECP_N, 256),
        ("NIST P-521 p", P521_P, 521),
        ("NIST P-521 n", P521_N, 521),
    ]:
        k_half = Fraction(5, 3) + Fraction(8, 3) * Fraction((1 << m_full) - q, 1 << m_full)
        k_full = Fraction(3, 1) + Fraction(4, 1) * Fraction((1 << m_full) - q, 1 << m_full)
        assert k_half <= Fraction(500001, 300000), f"{name}: k_half={float(k_half)}"
        assert k_full <= Fraction(3000001, 1000000), f"{name}: k_full={float(k_full)}"
        print(f"  {name:14s}: K_half={float(k_half):.9f} <= 500001/300000, K_full={float(k_full):.9f} <= 3000001/1000000")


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

    # Exhaustive check across all 255 subsets of [8] with shifted grids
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

    # Exact rational power bounds used in Track33.lean
    assert (lam ** 16) <= Fraction(141018, 100000) * (2 ** 6)
    assert (lam ** 128) <= Fraction(39101, 40000) * (2 ** 52)
    assert (lam ** 255) <= Fraction(40, 53) * (Fraction(39101, 40000) ** 2) * (2 ** 104)
    assert (lam ** 520) <= (lam ** 8) * (Fraction(39101, 40000) ** 4) * (2 ** 208)
    assert (lam ** 242) <= (Fraction(141018, 100000) ** 15) * (lam ** 2) * (2 ** 90)
    assert (lam ** 491) <= (Fraction(39101, 40000) ** 3) * (Fraction(141018, 100000) ** 6) * (lam ** 11) * (2 ** 192)
    assert (lam ** 22) <= Fraction(141018, 100000) * (lam ** 6) * (2 ** 6)
    assert (lam ** 81) <= (Fraction(141018, 100000) ** 5) * lam * (2 ** 30)
    print("  All 8 rational power bounds (exp=16, 22, 81, 128, 242, 255, 491, 520) exact-checked!")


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

    # 1. BIP-340 paired-sine identity + sin^2 minorant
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

    # 2. Taproot symmetric cos^2 minorant: for all k in [1, n-1],
    #    ((-1)^{n < 4k < 3n}) * cos(2 pi k / n) >= cos^2(2 pi k / n)
    for k in range(1, n):
        mid = (n < 4 * k < 3 * n)
        sgn = -1.0 if mid else 1.0
        cval = math.cos(2.0 * math.pi * k / n)
        assert sgn * cval >= cval * cval - 1e-12

    # 3. Bit-j shifted-sine minorant:
    #    ((-1)^{(x // 2^j) % 2}) * sin(2 pi (x + 1/2) / 2^{j+1}) >= sin^2(2 pi (x + 1/2) / 2^{j+1})
    for j in range(1, 8):
        for x in range(256):
            bit = (x >> j) & 1
            sgn = -1.0 if bit else 1.0
            ang = 2.0 * math.pi * (x + 0.5) / (1 << (j + 1))
            sval = math.sin(ang)
            assert sgn * sval >= sval * sval - 1e-12
            assert abs(sval * sval - (0.5 - 0.5 * math.cos(2.0 * ang))) < 1e-12

    print(f"  BIP-340 paired-sine ({lhs:.4f} >= {sin2_val:.4f}), Taproot cos^2, and bit-j shifted-sine verified!")


def verify_section4_flagship_bounds() -> None:
    print("\n[Section 4 / A1.4] Exact Rational Verification of All 12 Zero-Hypothesis Flagships...")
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
    assert 3 * secpC < (1 << 3)  # 2^255 / (3 * secpC * 2^232) = 2^23 / (3 * secpC) > 2^20 => MC >= 21
    assert (1 << 23) / (3 * secpC) > 1984197
    assert (Fraction(1 << 23) / (3 * secpC)) ** 100 > (1 << 2092)
    assert 3 * p521C < (1 << 7)  # 2^520 / (3 * p521C * 2^468) = 2^52 / (3 * p521C) > 2^45 => MC >= 46
    assert (Fraction(1 << 52) / (3 * p521C)) ** 100 > (1 << 4583)

    # 2. Taproot symmetric ECDLP (MC >= 19 on secp256k1, MC >= 44 on P-521)
    assert 12 * secpC + Fraction(1, 1000) < (1 << 5)   # 2^255 / (B * 2^232) > 2^18 => MC >= 19
    assert 12 * p521C + Fraction(1, 1000) < (1 << 9)   # 2^520 / (B * 2^468) > 2^43 => MC >= 44

    # 3. BIP-340 lift_x(x) -> lsb(k) (MC >= 18 on secp256k1, MC >= 43 on P-521)
    assert 30 * secpC + Fraction(1, 1000) < (1 << 6)   # => MC >= 18
    assert 30 * p521C + Fraction(1, 1000) < (1 << 10)  # => MC >= 43

    # 4. Scalar multiplication single output bits: LSB, MSB, and EVERY bit j
    assert 9 * secpC + Fraction(1, 1000) < (1 << 4)    # LSB/MSB secp => MC >= 20
    assert 9 * p521C + Fraction(1, 1000) < (1 << 8)    # LSB/MSB P-521 => MC >= 45
    assert Fraction(200, 99) * (Fraction(9, 2) * 181 * secpC + Fraction(1, 1000)) < (1 << 12)  # ALL j secp => MC >= 12
    assert Fraction(200, 99) * (Fraction(9, 2) * 365 * p521C + Fraction(1, 1000)) < (1 << 17)  # ALL j P-521 => MC >= 36

    print(
        f"  secp256k1 (secpC={float(secpC):.6f}): "
        "isValidX MC>=21 (MAJ>2^20.92), Taproot MC>=19, BIP-340 MC>=18, LSB/MSB MC>=20, ALL-bit MC>=12!"
    )
    print(
        f"  NIST P-521 (p521C={float(p521C):.6f}): "
        "isValidX MC>=46 (MAJ>2^45.83), Taproot MC>=44, BIP-340 MC>=43, LSB/MSB MC>=45, ALL-bit MC>=36!"
    )


def verify_section5_tier_A2_signRank_and_multioutput() -> None:
    print("\n[Section 5 / A2.1 & A2.2] Arbitrary-Partition signRank/UPP & Multi-Output Sharing...")
    lam = Fraction(53, 40)
    K_half = Fraction(500001, 300000)
    K_full = Fraction(3000001, 1000000)

    # A2.1: Arbitrary bit-partition signRank on secp256k1 (s=242, t=13) and P-521 (s=491, t=29)
    # R <= 2^s + 2^t * 6 * sqrt(p) * K_half * (9/7) * (53/40)^s
    # secp256k1: (53/40)^242 <= (141018/100000)^15 * (53/40)^2 * 2^90 = c242 * 2^98 (with c242 = ... / 2^8)
    c242 = (Fraction(141018, 100000) ** 15) * (lam ** 2) / (1 << 8)
    assert (lam ** 242) <= c242 * (1 << 98)
    # R_secp <= (8 + 6 * K_half * (9/7) * c242) * 2^239  (since 2^242 = 8 * 2^239 and 2^13 * 2^128 * 2^98 = 2^239)
    R_secp_coeff = 8 + 6 * K_half * Fraction(9, 7) * c242
    assert (53 ** 2) * R_secp_coeff < (1 << 16)
    sr_secp = 54
    assert math.ceil(math.log2(sr_secp)) == 6
    print(
        f"  A2.1 secp256k1 (242, 13): R_coeff={float(R_secp_coeff):.5f}, "
        f"sqrt(2^16/R_coeff)={math.sqrt((1<<16)/float(R_secp_coeff)):.3f} > 53 => signRank >= {sr_secp}, UPP >= 6!"
    )

    # NIST P-521: (53/40)^491 <= (39101/40000)^3 * (141018/100000)^6 * (53/40)^11 * 2^192 = c491 * 2^199
    c491 = (Fraction(39101, 40000) ** 3) * (Fraction(141018, 100000) ** 6) * (lam ** 11) / (1 << 7)
    assert (lam ** 491) <= c491 * (1 << 199)
    # 2^491 = 8 * 2^488, and 2^29 * (14143/10000 * 2^260) * 2^199 = (14143/10000) * 2^488
    R_p521_coeff = 8 + 6 * Fraction(14143, 10000) * K_half * Fraction(9, 7) * c491
    assert (11759 ** 2) * R_p521_coeff < (1 << 32)
    sr_p521 = 11760
    assert math.ceil(math.log2(sr_p521)) == 14
    print(
        f"  A2.1 NIST P-521 (491, 29): R_coeff={float(R_p521_coeff):.5f}, "
        f"sqrt(2^32/R_coeff)={math.sqrt((1<<32)/float(R_p521_coeff)):.3f} > 11759 => signRank >= {sr_p521}, UPP >= 14!"
    )

    # Small-prime ground-truth verification of A2.2 block factorization & 2D grid split
    p_sm, m_sm, d_sm = 251, 7, 3
    Q_sm = 32  # Q * 2^d = 256 >= p_sm = 251, tail = 5
    M_sm = 1 << (m_sm + 2)  # 512
    L_sm = 1 << (m_sm + 2 - d_sm)  # 64
    c_bits = [1, 0, 1]
    for xi in range(p_sm):
        direct = sum(
            ((-1) ** sum(c_bits[i] * ((x >> i) & 1) for i in range(d_sm)))
            * cmath.exp(-2j * math.pi * xi * x / p_sm)
            for x in range(Q_sm * (1 << d_sm))
        )
        w_part = sum(
            ((-1) ** sum(c_bits[i] * ((r >> i) & 1) for i in range(d_sm)))
            * cmath.exp(-2j * math.pi * xi * r / p_sm)
            for r in range(1 << d_sm)
        )
        d_part = sum(
            cmath.exp(-2j * math.pi * xi * (q * (1 << d_sm)) / p_sm) for q in range(Q_sm)
        )
        assert abs(direct - w_part * d_part) < 1e-9
    # Check 2D grid split t = t0 + r * L_sm
    lhs_grid = sum(
        abs(
            sum(
                ((-1) ** sum(c_bits[i] * ((x >> i) & 1) for i in range(d_sm)))
                * cmath.exp(2j * math.pi * (t / M_sm) * x)
                for x in range(Q_sm * (1 << d_sm))
            )
        )
        for t in range(M_sm)
    ) / M_sm
    rhs_grid = (
        float(Fraction(9, 7))
        * (float(lam) ** d_sm)
        * ((2.0 / math.pi) * math.log(L_sm) + 2.0)
    )
    assert lhs_grid <= rhs_grid + 1e-9

    # Exact rational margins for A2.2 truncated multi-output k -> x_{0..d-1}(kG)
    # secp256k1: d = 22, Q = 2^234 - 2^10, Q * 2^22 = SECP_P + 977, tail = 977, L = 2^235
    Q_secp = (1 << 234) - (1 << 10)
    assert Q_secp * (1 << 22) == SECP_P + 977
    assert Q_secp <= (1 << 234)  # <= L/2 where L = 2^235
    # (2/pi) ln(2^235) + 2 <= 106 (exact: (2/3.14159)*235*0.69315 + 2 = 105.702 <= 106)
    assert (2.0 / math.pi) * 235 * math.log(2.0) + 2.0 < 106.0
    # Bound gL1_secp <= K_full * (9/7) * (53/40)^22 * 106 <= 200000
    gL1_secp = K_full * Fraction(9, 7) * (Fraction(141018, 100000) * (lam ** 6) * (1 << 6)) * 106
    assert gL1_secp < 200000
    secpC = (
        Fraction(500001, 300000)
        * Fraction(164143, 140000)
        * Fraction(40, 53)
        * (Fraction(39101, 40000) ** 2)
    )
    # Total bias numerator: (1 + 977) + 3 * secpC * 2^232 * (gL1_secp + 977) < 2^255 / 8 = 2^252
    assert 3 * secpC * (200000 + 977) + 1 < (1 << 20)
    print(
        f"  A2.2 secp256k1 (d=22, tail=977): gL1<={float(gL1_secp):.1f}, "
        f"bias<={float((3*secpC*(gL1_secp+977)+1)/(1<<23)):.5f} < 1/8 (m=3) => MC >= 25, C_B2^nl >= 25!"
    )

    # NIST P-521: d = 81, Q = 2^440, Q * 2^81 = P521_P + 1, tail = 1, L = 2^441
    Q_p521 = 1 << 440
    assert Q_p521 * (1 << 81) == P521_P + 1
    assert (2.0 / math.pi) * 441 * math.log(2.0) + 2.0 < 197.0
    gL1_p521 = K_full * Fraction(9, 7) * ((Fraction(141018, 100000) ** 5) * lam * (1 << 30)) * 197
    p521C = (
        Fraction(14143, 10000)
        * Fraction(500001, 300000)
        * Fraction(164143, 140000)
        * (Fraction(53, 40) ** 8)
        * (Fraction(39101, 40000) ** 4)
    )
    # 3 * p521C * 2^468 * (gL1_p521 + 1) + 2 < 2^520 / 8 = 2^517 = 2^49 * 2^468
    assert 3 * p521C * (gL1_p521 + 1) + 1 < (1 << 49)
    print(
        f"  A2.2 NIST P-521 (d=81, tail=1): gL1<={float(gL1_p521):.3e}, "
        f"bias<={float((3*p521C*(gL1_p521+1)+1)/(1<<52)):.5f} < 1/8 (m=3) => MC >= 84, C_B2^nl >= 84!"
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
